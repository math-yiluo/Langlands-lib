import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.Representation.Hecke.ActionIntegrand
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible

/-! # The formal degree of a finite-dimensional representation of a group compact modulo
its centre

For a topological group `G` whose central quotient `Q = G ⧸ Z(G)` is compact, a Haar measure
`ν` on `Q` of total mass `M` and a smooth irreducible finite-dimensional complex
representation `τ` of `G` of dimension `N`, the Schur orthogonality relations hold with formal
degree `N / M`: `IsCentralFormalDegree ν τ (N / M)` (`isCentralFormalDegree_of_compactSpace`).
-/

noncomputable section

namespace Langlands.Representation

open MeasureTheory Langlands.BaseChange

universe uG uW

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
  [CompactSpace (G ⧸ Subgroup.center G)]
  {W : Type uW} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- **Schur orthogonality on a compact central quotient.** For a Haar measure `ν` on the
compact quotient `G ⧸ Z(G)` and a smooth irreducible finite-dimensional representation `τ`,
the formal degree of `τ` for `ν` is `dim τ / ν(G ⧸ Z(G))`. The averaged operator
`y ↦ ∫ ℓ₂(τ(g⁻¹) y) τ(g) v₁ dν(gZ)` commutes with `τ`, hence is a scalar by Schur's lemma, and
its trace is `ν(G ⧸ Z(G)) ℓ₂(v₁)`. -/
theorem isCentralFormalDegree_of_compactSpace (ν : Measure (G ⧸ Subgroup.center G))
    [ν.IsHaarMeasure] (τ : _root_.Representation ℂ G W) (hτ : IsSmooth τ)
    (hirr : τ.IsIrreducible) :
    IsCentralFormalDegree ν τ ((Module.finrank ℂ W : ℝ) / (ν Set.univ).toReal) := by
  classical
  let : τ.IsIrreducible := hirr
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) τ.asModule
  -- Schur's lemma for endomorphisms commuting with `τ`
  have hschur : ∀ A : Module.End ℂ W, (∀ (h : G) (y : W), A (τ h y) = τ h (A y)) →
      ∃ s : ℂ, A = s • (1 : Module.End ℂ W) := by
    intro A hA
    let A' : τ.IntertwiningMap τ := A.intertwiningMap_of_isIntertwiningMap τ τ hA
    obtain ⟨s, hs⟩ :=
      (_root_.Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
        (ρ := τ)).2 A'
    refine ⟨s, ?_⟩
    ext y
    exact (congrArg (fun B : τ.IntertwiningMap τ => B y) hs).symm
  -- central elements act by scalars
  have hcentral : ∀ z ∈ Subgroup.center G, ∃ c : ℂ, ∀ x : W, τ z x = c • x := by
    intro z hz
    obtain ⟨c, hc⟩ := hschur (τ z) (fun h y => by
      change (τ z * τ h) y = (τ h * τ z) y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz h])
    exact ⟨c, fun x => by rw [hc]; rfl⟩
  -- the mass of the quotient
  have hM0 : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne ν)
  have hMt : ν Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hMpos : 0 < (ν Set.univ).toReal := ENNReal.toReal_pos hM0 hMt
  have hNpos : 0 < (Module.finrank ℂ W : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := W)
  refine ⟨div_pos hNpos hMpos, ?_⟩
  intro v₁ v₂ ℓ₁ ℓ₂
  -- a norm on `W`
  let b := Module.finBasis ℂ W
  let : NormedAddCommGroup W :=
    NormedAddCommGroup.induced W (Fin (Module.finrank ℂ W) → ℂ) b.equivFun b.equivFun.injective
  let : NormedSpace ℂ W := NormedSpace.induced ℂ W (Fin (Module.finrank ℂ W) → ℂ) b.equivFun
  -- the averaged integrand on `G`
  let a₀ : W → G → W := fun y g => ℓ₂.val (τ g⁻¹ y) • τ g v₁
  have ha₀ : ∀ (y : W) (g : G), ∀ z ∈ Subgroup.center G, a₀ y (g * z) = a₀ y g := by
    intro y g z hz
    obtain ⟨c, hc⟩ := hcentral z hz
    obtain ⟨c', hc'⟩ := hcentral z⁻¹ (Subgroup.inv_mem _ hz)
    have hcc : ∀ x : W, (c' * c) • x = x := by
      intro x
      have h1 : τ z⁻¹ (τ z x) = x := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [hc x, map_smul, hc' x, smul_smul] at h1
      rw [mul_comm]
      exact h1
    change ℓ₂.val (τ (g * z)⁻¹ y) • τ (g * z) v₁ = ℓ₂.val (τ g⁻¹ y) • τ g v₁
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hc v₁,
      hc' (τ g⁻¹ y), map_smul, map_smul, smul_eq_mul, smul_smul, mul_comm c' _, mul_assoc,
      ← smul_smul, hcc]
  have hlc₀ : ∀ y : W, IsLocallyConstant (a₀ y) := by
    intro y
    have h1 : IsLocallyConstant fun g : G => ℓ₂.val (τ g⁻¹ y) :=
      ((Hecke.orbitMap_locallyConstant τ (hτ y)).comp_continuous continuous_inv).comp ℓ₂.val
    exact h1.comp₂ (Hecke.orbitMap_locallyConstant τ (hτ v₁)) (fun c x => c • x)
  -- its descent to the central quotient
  let a : W → G ⧸ Subgroup.center G → W := fun y =>
    Quotient.lift (a₀ y) (by
      intro g g' hgg'
      have hz : g⁻¹ * g' ∈ Subgroup.center G := QuotientGroup.eq.mp (Quotient.sound hgg')
      have hg' : g' = g * (g⁻¹ * g') := by group
      rw [hg', ha₀ y g _ hz])
  have ha_mk : ∀ (y : W) (g : G), a y (QuotientGroup.mk g) = a₀ y g := fun _ _ => rfl
  have hcont : ∀ y : W, Continuous (a y) := fun y =>
    (QuotientGroup.isQuotientMap_mk (Subgroup.center G)).continuous_iff.mpr (hlc₀ y).continuous
  have hint : ∀ y : W, Integrable (a y) ν := fun y =>
    (hcont y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha_add : ∀ (y y' : W) (q : G ⧸ Subgroup.center G), a (y + y') q = a y q + a y' q := by
    intro y y' q
    induction q using Quotient.inductionOn with
    | h g =>
      change ℓ₂.val (τ g⁻¹ (y + y')) • τ g v₁ =
        ℓ₂.val (τ g⁻¹ y) • τ g v₁ + ℓ₂.val (τ g⁻¹ y') • τ g v₁
      rw [map_add, map_add, add_smul]
  have ha_smul : ∀ (c : ℂ) (y : W) (q : G ⧸ Subgroup.center G), a (c • y) q = c • a y q := by
    intro c y q
    induction q using Quotient.inductionOn with
    | h g =>
      change ℓ₂.val (τ g⁻¹ (c • y)) • τ g v₁ = c • (ℓ₂.val (τ g⁻¹ y) • τ g v₁)
      rw [map_smul, map_smul, smul_eq_mul, smul_smul]
  -- the averaged operator
  let A : Module.End ℂ W :=
    { toFun := fun y => ∫ q, a y q ∂ν
      map_add' := fun y y' => by
        simp only [ha_add]
        exact integral_add (hint y) (hint y')
      map_smul' := fun c y => by
        simp only [ha_smul, RingHom.id_apply]
        exact integral_smul c (a y) }
  have hA : ∀ y : W, A y = ∫ q, a y q ∂ν := fun _ => rfl
  have hcomm : ∀ (h : G) (y : W), A (τ h y) = τ h (A y) := by
    intro h y
    have heval : (∫ q, τ h (a y q) ∂ν) = τ h (∫ q, a y q ∂ν) :=
      (τ h).toContinuousLinearMap.integral_comp_comm (hint y)
    rw [hA, hA, ← heval,
      ← integral_mul_left_eq_self (μ := ν) (fun q => τ h (a y q)) (QuotientGroup.mk h⁻¹)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g =>
      change a (τ h y) (QuotientGroup.mk g) =
        τ h (a y (QuotientGroup.mk h⁻¹ * QuotientGroup.mk g))
      rw [← QuotientGroup.mk_mul, ha_mk, ha_mk]
      change ℓ₂.val (τ g⁻¹ (τ h y)) • τ g v₁ =
        τ h (ℓ₂.val (τ (h⁻¹ * g)⁻¹ y) • τ (h⁻¹ * g) v₁)
      rw [map_smul, mul_inv_rev, inv_inv, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, ← Module.End.mul_apply (τ h), ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_apply]
  obtain ⟨s, hs⟩ := hschur A hcomm
  -- the trace of the averaged operator
  have trace_eq_sum : ∀ B : Module.End ℂ W,
      LinearMap.trace ℂ W B = ∑ i, b.coord i (B (b i)) := by
    intro B
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [LinearMap.toMatrix_apply, Matrix.diag_apply, Module.Basis.coord_apply]
  have htrace_pt : ∀ q : G ⧸ Subgroup.center G,
      (∑ i, b.coord i (a (b i) q)) = ℓ₂.val v₁ := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      have h1 := trace_eq_sum ((ℓ₂.val ∘ₗ τ g⁻¹).smulRight (τ g v₁))
      have h2 : τ g⁻¹ (τ g v₁) = v₁ := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rw [LinearMap.trace_smulRight, LinearMap.comp_apply, h2] at h1
      rw [h1]
      rfl
  have htrace_A : LinearMap.trace ℂ W A = ((ν Set.univ).toReal : ℂ) * ℓ₂.val v₁ := by
    have hcoord (i : Fin (Module.finrank ℂ W)) :
        b.coord i (A (b i)) = ∫ q, b.coord i (a (b i) q) ∂ν :=
      ((b.coord i).toContinuousLinearMap.integral_comp_comm (hint (b i))).symm
    rw [trace_eq_sum A]
    simp_rw [hcoord]
    have hi (i : Fin (Module.finrank ℂ W)) :
        Integrable (fun q => b.coord i (a (b i) q)) ν := by
      have hc := (b.coord i).continuous_of_finiteDimensional.comp (hcont (b i))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    simp_rw [htrace_pt]
    rw [integral_const, Complex.real_smul]
    rfl
  have hs_eq : s * (Module.finrank ℂ W : ℂ) = ((ν Set.univ).toReal : ℂ) * ℓ₂.val v₁ := by
    rw [← htrace_A, hs, map_smul, LinearMap.trace_one, smul_eq_mul]
  -- the coefficient integral
  let t : G ⧸ Subgroup.center G → ℂ := fun q => ℓ₁.val (a v₂ q)
  have htcont : Continuous t := ℓ₁.val.continuous_of_finiteDimensional.comp (hcont v₂)
  refine ⟨t, fun g => ?_, htcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  · change ℓ₁.val (ℓ₂.val (τ g⁻¹ v₂) • τ g v₁) = ℓ₁.val (τ g v₁) * ℓ₂.val (τ g⁻¹ v₂)
    rw [map_smul, smul_eq_mul, mul_comm]
  · have hti : (∫ q, t q ∂ν) = ℓ₁.val (A v₂) :=
      ℓ₁.val.toContinuousLinearMap.integral_comp_comm (hint v₂)
    rw [hti, hs]
    have hN : (Module.finrank ℂ W : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hM : ((ν Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMpos.ne'
    have hs' : s = ((ν Set.univ).toReal : ℂ) * ℓ₂.val v₁ / (Module.finrank ℂ W : ℂ) := by
      rw [← hs_eq, mul_div_assoc, div_self hN, mul_one]
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul, hs']
    push_cast
    field_simp

end Langlands.Representation
