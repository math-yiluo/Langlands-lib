import Langlands.Shimura.Unitary.ClosedIrreducibleArchimedeanConstituentStatement
import Langlands.Shimura.Unitary.HarrisUnitaryKFiniteIrreducibilityStatement
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Langlands.TraceFormula.L2Factorization.AdelicSetting
import Langlands.TraceFormula.RestrictedTensor.UnitaryOccurrence
import Langlands.TraceFormula.RestrictedTensor.Archimedean
import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-!
# Reduction of archimedean constituent uniqueness to Harish-Chandra irreducibility

The restriction of the adelic summand to the infinite factor contains a closed irreducible
unitary subrepresentation. Adjoints of intertwiners into the summand give nonzero realizations
of each embedded irreducible `(𝔤, K₀,∞)`-module in this common subrepresentation.
`HarrisUnitaryKFiniteIrreducibilityStatement` identifies both images with its `K₀,∞`-finite
vectors, and uniqueness of derivatives gives the Lie algebra equivariance of the resulting
isomorphism.
-/

noncomputable section

open Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.ArchimedeanConstituent

open Langlands.TraceFormula.IsotypicTrace

/-! ## Adjoints of intertwiners into an irreducible unitary representation -/

section Adjoint

variable {M A : Type} [Group M] [Group A]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Let `πA` be an irreducible unitary representation of `A`, and `ι : M →* A` such that every
element of `A` is `ι g * c` with `c` commuting with the image of `ι`. For a nonzero closed
`ι(M)`-invariant subspace `W` and a nonzero vector `x`, there is a bounded operator `S : E → W`
intertwining `πA ∘ ι` with the action on `W` and with `S x ≠ 0`. -/
theorem exists_intertwiner_apply_ne_zero (πA : A →* (E →L[ℂ] E))
    (hπ : ∀ a x y, inner ℂ (πA a x) (πA a y) = inner ℂ x y) (ι : M →* A)
    (hsplit : ∀ a, ∃ g c, a = ι g * c ∧ ∀ g', ι g' * c = c * ι g')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, πA a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (W : Submodule ℂ E) [CompleteSpace W] (hW0 : W ≠ ⊥)
    (hWinv : ∀ g, ∀ x ∈ W, (πA.comp ι) g x ∈ W) {x : E} (hx : x ≠ 0) :
    ∃ S : E →L[ℂ] W, (∀ g y, S (πA (ι g) y) = restrictAction (πA.comp ι) W hWinv g (S y)) ∧
      S x ≠ 0 := by
  set σ := restrictAction (πA.comp ι) W hWinv with hσ
  have hσinner : ∀ g (u v : W), inner ℂ (σ g u) (σ g v) = inner ℂ u v :=
    restrictAction_inner (πA.comp ι) W hWinv (fun g => hπ (ι g))
  let J : Archimedean.boundedIntertwiners σ (πA.comp ι) := ⟨W.subtypeL, fun g z => rfl⟩
  have hJ : J.val ≠ 0 := by
    intro h
    apply hW0
    rw [eq_bot_iff]
    intro z hz
    have := congrArg (fun T : W →L[ℂ] E => T ⟨z, hz⟩) h
    simpa [J] using this
  have hspan := Langlands.TraceFormula.RestrictedTensor.span_boundedIntertwiners_eq_top
    πA ι σ hsplit hirr J hJ
  -- some intertwiner has nonzero adjoint at `x`
  obtain ⟨T, hT⟩ : ∃ T : Archimedean.boundedIntertwiners σ (πA.comp ι),
      ContinuousLinearMap.adjoint T.val x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hx
    have hle : Submodule.span ℂ {z : E | ∃ (T : Archimedean.boundedIntertwiners σ (πA.comp ι))
        (u : W), z = T.val u} ≤ (ℂ ∙ x)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨T, u, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
        ← ContinuousLinearMap.adjoint_inner_left, hcon T, inner_zero_left]
    have hcl := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    rw [hspan] at hcl
    have hxx : x ∈ (ℂ ∙ x)ᗮ := hcl Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hxx
    exact inner_self_eq_zero.mp hxx
  refine ⟨ContinuousLinearMap.adjoint T.val, fun g y => ?_, hT⟩
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : inner ℂ w (σ g (ContinuousLinearMap.adjoint T.val y)) =
      inner ℂ (σ g⁻¹ w) (ContinuousLinearMap.adjoint T.val y) := by
    rw [← hσinner g⁻¹ w, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, T.property g⁻¹ w]
  change inner ℂ (T.val w) (πA (ι g) y) = inner ℂ (πA (ι g⁻¹) (T.val w)) y
  rw [← hπ (ι g) (πA (ι g⁻¹) (T.val w)) y, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one, map_one, one_apply_eq_self]

end Adjoint

/-! ## Continuity of orbits in an irreducible unitary representation -/

section Orbit

variable {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- In a representation `τ` by isometries whose only closed invariant subspaces are `⊥` and `⊤`,
if one nonzero vector has an orbit map continuous at `1`, then every orbit map is continuous. -/
theorem continuous_orbit_of_continuousAt_one (τ : M →* (H →L[ℂ] H))
    (hτ : ∀ g x, ‖τ g x‖ = ‖x‖)
    (hirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, τ g x ∈ Q) →
      Q = ⊥ ∨ Q = ⊤)
    {x₀ : H} (hx₀ : x₀ ≠ 0) (hc : ContinuousAt (fun g => τ g x₀) 1) (x : H) :
    Continuous fun g => τ g x := by
  let Q : Submodule ℂ H :=
    { carrier := {x | Continuous fun g => τ g x}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact ha.add hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero]
        exact continuous_const
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, map_smul] at *
        exact ha.const_smul c }
  have hmem : ∀ y, y ∈ Q ↔ Continuous fun g => τ g y := fun y => Iff.rfl
  have hQcl : IsClosed (Q : Set H) := by
    refine isClosed_of_closure_subset fun w hw => ?_
    rw [SetLike.mem_coe, hmem, continuous_iff_continuousAt]
    intro b
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨w', hw'Q, hww'⟩ := Metric.mem_closure_iff.mp hw (ε / 3) (by positivity)
    have hw'c : Continuous fun g => τ g w' := (hmem w').mp hw'Q
    have hb := Metric.tendsto_nhds.mp (hw'c.tendsto b) (ε / 3) (by positivity)
    filter_upwards [hb] with a ha
    have h1 : dist (τ a w) (τ a w') = dist w w' := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hτ]
    have h2 : dist (τ b w') (τ b w) = dist w w' := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hτ, norm_sub_rev]
    calc dist (τ a w) (τ b w)
        ≤ dist (τ a w) (τ a w') + dist (τ a w') (τ b w') + dist (τ b w') (τ b w) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [h1, h2]
          exact add_lt_add (add_lt_add hww' ha) hww'
      _ = ε := by ring
  have hinv : ∀ g, ∀ y ∈ Q, τ g y ∈ Q := by
    intro g y hy
    rw [hmem] at hy ⊢
    have h : ∀ h, τ h (τ g y) = τ (h * g) y := fun h => by
      rw [map_mul]
      rfl
    simp_rw [h]
    exact hy.comp (continuous_mul_const g)
  have hx₀Q : x₀ ∈ Q := by
    rw [hmem, continuous_iff_continuousAt]
    intro g₀
    have heq : (fun g => τ g x₀) = fun g => τ g₀ (τ (g₀⁻¹ * g) x₀) := by
      funext g
      change τ g x₀ = (τ g₀ * τ (g₀⁻¹ * g)) x₀
      rw [← map_mul, mul_inv_cancel_left]
    rw [heq]
    exact (τ g₀).continuous.continuousAt.comp
      (ContinuousAt.comp_of_eq hc (continuous_const.mul continuous_id).continuousAt
        (by simp))
  have hQ : Q = ⊤ := (hirr Q hQcl hinv).resolve_left fun h =>
    hx₀ ((Submodule.eq_bot_iff Q).mp h x₀ hx₀Q)
  exact (hmem x).mp (hQ ▸ Submodule.mem_top)

end Orbit

/-! ## Curves in `σ.unitary` -/

section Curve

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

open Classical in
/-- A map on `σ.unitary` is continuous at `1` as soon as its composite with every tangent curve
with tangent vector `0` is continuous at `0`. A sequence `g_k → 1` along which the map does not
converge is reparametrized as the curve taking the value `g_j` at `t = 2^{-j}`, with entries
within `4^{-j} = t²` of those of `1`, and `1` elsewhere. -/
theorem continuousAt_one_of_tangent_zero [Finite I] {Y : Type} [TopologicalSpace Y]
    (f : (harrisArchimedeanInvolution n I d).unitary → Y)
    (h : ∀ c : ℝ → (harrisArchimedeanInvolution n I d).unitary,
      IsHarrisUnitaryTangent c 0 → ContinuousAt (f ∘ c) 0) :
    ContinuousAt f 1 := by
  let ent : (harrisArchimedeanInvolution n I d).unitary → I → Matrix (Fin n) (Fin n) ℂ :=
    fun g => ((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ)
  have hent : Continuous ent := Units.continuous_val.comp continuous_subtype_val
  have hent1 : ent 1 = 1 := rfl
  by_contra hf
  obtain ⟨Ω, hΩ, hfreq⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp hf
  have hS : ∀ k : ℕ, ∀ᶠ g in 𝓝 (1 : (harrisArchimedeanInvolution n I d).unitary),
      ∀ i a b, ‖ent g i a b - (1 : I → Matrix (Fin n) (Fin n) ℂ) i a b‖ ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    simp only [Filter.eventually_all]
    intro i a b
    have hc : Continuous fun g => ent g i a b := ((continuous_apply i).comp hent).matrix_elem a b
    have ht := hc.tendsto 1
    filter_upwards [ht (Metric.closedBall_mem_nhds _ (by positivity : (0 : ℝ) < (1 / 4) ^ k))]
      with g hg
    rwa [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hent1] at hg
  choose g hg using fun k => (hfreq.and_eventually (hS k)).exists
  let c : ℝ → (harrisArchimedeanInvolution n I d).unitary := fun t =>
    if hk : ∃ k : ℕ, (1 / 2 : ℝ) ^ k = t then g hk.choose else 1
  have hc0 : c 0 = 1 := by
    simp only [c]
    rw [dite_eq_right]
    rintro ⟨k, hk⟩
    exact pow_ne_zero k (by norm_num) hk
  have hbound : ∀ t i a b,
      ‖ent (c t) i a b - (1 : I → Matrix (Fin n) (Fin n) ℂ) i a b‖ ≤ t ^ 2 := by
    intro t i a b
    by_cases hk : ∃ k : ℕ, (1 / 2 : ℝ) ^ k = t
    · simp only [c, dite_eq_left hk]
      have hj := hk.choose_spec
      calc _ ≤ (1 / 4 : ℝ) ^ hk.choose := (hg hk.choose).2 i a b
        _ = ((1 / 2 : ℝ) ^ hk.choose) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        _ = t ^ 2 := by rw [hj]
    · simp only [c, dite_eq_right hk]
      rw [hent1, sub_self, norm_zero]
      positivity
  have htan : IsHarrisUnitaryTangent c 0 := by
    refine ⟨hc0, fun i a b => ?_⟩
    show HasDerivAt (fun t => ent (c t) i a b) 0 0
    have h0 : ent (c 0) i a b = (1 : I → Matrix (Fin n) (Fin n) ℂ) i a b := by
      rw [hc0]
      rfl
    have hO : (fun t : ℝ => ent (c t) i a b - ent (c 0) i a b) =O[𝓝 0] fun t => t ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => ?_)
      rw [h0, one_mul, norm_pow, Real.norm_eq_abs, sq_abs]
      exact hbound t i a b
    have ho := hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
    rw [hasDerivAt_iff_isLittleO]
    simpa using ho
  have hcont := h c htan
  rw [ContinuousAt, Function.comp_apply, hc0] at hcont
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : Tendsto (fun k : ℕ => f (c ((1 / 2 : ℝ) ^ k))) atTop (𝓝 (f 1)) := hcont.comp ht
  obtain ⟨k, hk⟩ := (h2.eventually hΩ).exists
  have hk' : ∃ j : ℕ, (1 / 2 : ℝ) ^ j = (1 / 2) ^ k := ⟨k, rfl⟩
  simp only [c, dite_eq_left hk'] at hk
  exact (hg _).1 hk

/-- Induction over `∏_{i ∈ I} 𝔤𝔩_n(ℂ)` from its real form, including the case `n = 0`, where
the Lie algebra is zero. -/
theorem harrisLie_induction [Fintype I] {p : HarrisUnitaryLieAlgebra n I → Prop}
    (hreal : ∀ X ∈ harrisUnitaryRealForm n I d, p X) (hzero : p 0)
    (hadd : ∀ X Y, p X → p Y → p (X + Y)) (hsmul : ∀ (c : ℂ) X, p X → p (c • X))
    (X : HarrisUnitaryLieAlgebra n I) : p X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hX : X = 0 :=
      HarrisUnitaryLieAlgebra.ext (funext fun i => Matrix.ext fun a _ => a.elim0)
    rw [hX]
    exact hzero
  · exact harrisUnitaryRealForm_induction hn hreal hzero hadd hsmul X

end Curve

/-! ## The archimedean place of `ℚ` in the adelic points -/

section Adelic

open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

/-- An adelic point with trivial components at all finite places is the archimedean point
obtained from its infinite component. -/
theorem ofInfinite_infinite_of_finite_trivial (g : AdelicGroupPoints F G)
    (h : ∀ v : FinitePlace F, atPlace F G (.inr v) g = 1) :
    ofInfinite F G (infinite F G g) = g := by
  apply ext_atPlace
  rintro (w | v)
  · change atInfinitePlace F G w _ = atInfinitePlace F G w g
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
      infinite_ofInfinite]
  · rw [h v, Langlands.TraceFormula.RestrictedTensor.finitePlace_of_infinite]

/-- A point inserted at an archimedean place is the archimedean point obtained from its infinite
component. -/
theorem ofInfinite_infinite_ofPlace_inl (w : NumberField.InfinitePlace F)
    (z : PlaceGroupPoints F G (.inl w)) :
    ofInfinite F G (infinite F G (ofPlace F G (.inl w) z)) = ofPlace F G (.inl w) z :=
  ofInfinite_infinite_of_finite_trivial G _ fun _ =>
    atPlace_ofPlace_of_ne F G _ _ Sum.inr_ne_inl z

/-- Over `ℚ`, every archimedean point is inserted at the unique archimedean place. -/
theorem exists_ofPlace_eq_ofInfinite (G : GroupScheme (Spec (CommRingCat.of ℚ)))
    [IsAffine G.X.left] (y : InfiniteAdelicGroupPoints ℚ G) :
    ∃ z, ofPlace ℚ G (.inl Rat.infinitePlace) z = ofInfinite ℚ G y := by
  have : ofInfinite ℚ G y ∈ (ofPlace ℚ G (.inl Rat.infinitePlace)).range := by
    rw [mem_range_ofPlace_iff]
    rintro (w | v) hj
    · exact absurd (congrArg Sum.inl (Subsingleton.elim w _)) hj
    · exact Langlands.TraceFormula.RestrictedTensor.finitePlace_of_infinite ℚ G v y
  exact this

end Adelic

/-! ## Realizations of `(𝔤, K₀,∞)`-modules in a unitary representation of `σ.unitary` -/

section Realization

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (τ : (harrisArchimedeanInvolution n I d).unitary →* (H →L[ℂ] H))
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisUnitaryK n I d) V)
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)

omit [Fintype I] in
/-- Let `emb : V → L` be `K₀,∞`-equivariant for linear maps `R g` of `L`, with derivative
`emb (π X v)` along tangent curves, and with image in a subspace `P`. A bounded operator
`S : L → H` intertwining `R` with `τ` on `P` turns `emb` into `S ∘ emb : V → H`, which is
`K₀,∞`-equivariant for `τ` and has derivative `S (emb (π X v))` along tangent curves. -/
theorem realization_comp {L : Type} [NormedAddCommGroup L] [NormedSpace ℂ L]
    (R : (harrisArchimedeanInvolution n I d).unitary → L →ₗ[ℂ] L) (P : Submodule ℂ L)
    (S : L →L[ℂ] H) (hS : ∀ g, ∀ y ∈ P, S (R g y) = τ g (S y))
    (emb : V →ₗ[ℂ] L) (hP : ∀ v, emb v ∈ P)
    (hK : ∀ (k : harrisUnitaryK n I d) v, emb (ρ k v) = R k (emb v))
    (hD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => R (c t) (emb v)) (emb (π X v)) 0) :
    (∀ (k : harrisUnitaryK n I d) v,
      ((S : L →ₗ[ℂ] H) ∘ₗ emb) (ρ k v) = τ k (((S : L →ₗ[ℂ] H) ∘ₗ emb) v)) ∧
    ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => τ (c t) (((S : L →ₗ[ℂ] H) ∘ₗ emb) v))
        (((S : L →ₗ[ℂ] H) ∘ₗ emb) (π X v)) 0 := by
  refine ⟨fun k v => ?_, fun c X hc v => ?_⟩
  · change S (emb (ρ k v)) = τ k (S (emb v))
    rw [hK, hS _ _ (hP v)]
  · change HasDerivAt (fun t => τ (c t) (S (emb v))) (S (emb (π X v))) 0
    have h : HasDerivAt (S ∘ fun t => R (c t) (emb v)) (S (emb (π X v))) 0 :=
      (S.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD c X hc v)
    have hf : (S ∘ fun t => R (c t) (emb v)) = fun t => τ (c t) (S (emb v)) :=
      funext fun t => hS (c t) _ (hP v)
    rwa [hf] at h

/-- A nonzero `K₀,∞`-equivariant map from an irreducible `(𝔤, K₀,∞)`-module `V` to `H` whose
derivatives along tangent curves are given by `π` is injective: its kernel is stable under `ρ`
and, by uniqueness of derivatives along one-parameter subgroups of the real form, under `π`. -/
theorem injective_of_realization (hirr : Langlands.Archimedean.IsIrreducibleGKModule ρ π)
    (ψ : V →ₗ[ℂ] H) (hψK : ∀ (k : harrisUnitaryK n I d) v, ψ (ρ k v) = τ k (ψ v))
    (hψD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => τ (c t) (ψ v)) (ψ (π X v)) 0) (hψ0 : ψ ≠ 0) :
    Function.Injective ψ := by
  rcases hirr.2 (LinearMap.ker ψ)
      (fun k w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        rw [hψK, hw, map_zero])
      (fun X w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        refine harrisLie_induction (d := d) (p := fun X => ψ (π X w) = 0) (fun Y hY => ?_)
          (by simp) (fun Y Z hY hZ => by simp [hY, hZ]) (fun a Y hY => by simp [hY]) X
        have h1 := hψD _ _ (isHarrisUnitaryTangent_realCurve hY) w
        rw [hw] at h1
        simp only [map_zero] at h1
        exact h1.unique (hasDerivAt_const (0 : ℝ) (0 : H))) with h | h
  · exact LinearMap.ker_eq_bot.mp h
  · exact absurd (LinearMap.ker_eq_top.mp h) hψ0

/-- For a nonzero realization `ψ` of a `(𝔤, K₀,∞)`-module in an irreducible unitary
representation `τ` with continuous orbits, the image of `ψ` is the space of `K₀,∞`-finite
vectors, granted `HarrisUnitaryKFiniteIrreducibilityStatement`. -/
theorem mem_range_iff_of_realization (hHC : HarrisUnitaryKFiniteIrreducibilityStatement)
    [CompleteSpace H] (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (hτc : ∀ x, Continuous fun g => τ g x)
    (hτirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, τ g x ∈ Q) →
      Q = ⊥ ∨ Q = ⊤)
    (hgk : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (ψ : V →ₗ[ℂ] H) (hψK : ∀ (k : harrisUnitaryK n I d) v, ψ (ρ k v) = τ k (ψ v))
    (hψD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => τ (c t) (ψ v)) (ψ (π X v)) 0) (hψ0 : ψ ≠ 0) (x : H) :
    x ∈ LinearMap.range ψ ↔
      Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => τ k x)) := by
  have hfin : ∀ v, Module.Finite ℂ
      (Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => τ k (ψ v))) := by
    intro v
    have hv : Module.Finite ℂ (Langlands.FiniteVectors.orbitSpan ρ v) := hgk.1 v
    have he : Submodule.span ℂ (Set.range fun k : harrisUnitaryK n I d => τ k (ψ v)) =
        (Langlands.FiniteVectors.orbitSpan ρ v).map ψ := by
      rw [Langlands.FiniteVectors.orbitSpan, Submodule.map_span, ← Set.range_comp]
      congr 1
      congr 1
      funext k
      exact (hψK k v).symm
    rw [he]
    infer_instance
  constructor
  · rintro ⟨v, rfl⟩
    exact hfin v
  · intro hx
    exact hHC n I d H τ hτ hτc hτirr (LinearMap.range ψ) (LinearMap.range_eq_bot.not.mpr hψ0)
      (by rintro _ ⟨v, rfl⟩; exact hfin v)
      (by rintro k _ ⟨v, rfl⟩; exact ⟨ρ k v, hψK k v⟩)
      (by rintro c X hc _ ⟨v, rfl⟩; exact ⟨ψ (π X v), ⟨π X v, rfl⟩, hψD c X hc v⟩) x hx

/-- Two irreducible `(𝔤, K₀,∞)`-modules realized, through nonzero `K₀,∞`-equivariant maps with
derivatives given by `π` and `π'`, in the same irreducible unitary representation `τ` with
continuous orbits are isomorphic, granted `HarrisUnitaryKFiniteIrreducibilityStatement`: both
images are the space of `K₀,∞`-finite vectors. -/
theorem exists_gkEquiv_of_realizations (hHC : HarrisUnitaryKFiniteIrreducibilityStatement)
    [CompleteSpace H] (hτ : ∀ g x y, inner ℂ (τ g x) (τ g y) = inner ℂ x y)
    (hτc : ∀ x, Continuous fun g => τ g x)
    (hτirr : ∀ Q : Submodule ℂ H, IsClosed (Q : Set H) → (∀ g, ∀ x ∈ Q, τ g x ∈ Q) →
      Q = ⊥ ∨ Q = ⊤)
    (hgk : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (hirr : Langlands.Archimedean.IsIrreducibleGKModule ρ π)
    (ψ : V →ₗ[ℂ] H) (hψK : ∀ (k : harrisUnitaryK n I d) v, ψ (ρ k v) = τ k (ψ v))
    (hψD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => τ (c t) (ψ v)) (ψ (π X v)) 0) (hψ0 : ψ ≠ 0)
    {V' : Type} [AddCommGroup V'] [Module ℂ V']
    (ρ' : Representation ℂ (harrisUnitaryK n I d) V')
    (π' : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V')
    (hgk' : (harrisUnitaryPair n I d).IsGKModule ρ' π')
    (hirr' : Langlands.Archimedean.IsIrreducibleGKModule ρ' π')
    (ψ' : V' →ₗ[ℂ] H) (hψK' : ∀ (k : harrisUnitaryK n I d) v, ψ' (ρ' k v) = τ k (ψ' v))
    (hψD' : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => τ (c t) (ψ' v)) (ψ' (π' X v)) 0) (hψ0' : ψ' ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] V', (∀ (k : harrisUnitaryK n I d) v, e (ρ k v) = ρ' k (e v)) ∧
      ∀ X v, e (π X v) = π' X (e v) := by
  have hinj := injective_of_realization τ ρ π hirr ψ hψK hψD hψ0
  have hinj' := injective_of_realization τ ρ' π' hirr' ψ' hψK' hψD' hψ0'
  have hR : LinearMap.range ψ = LinearMap.range ψ' := by
    ext x
    rw [mem_range_iff_of_realization τ ρ π hHC hτ hτc hτirr hgk ψ hψK hψD hψ0,
      mem_range_iff_of_realization τ ρ' π' hHC hτ hτc hτirr hgk' ψ' hψK' hψD' hψ0']
  let e : V ≃ₗ[ℂ] V' := (LinearEquiv.ofInjective ψ hinj).trans
    ((LinearEquiv.ofEq _ _ hR).trans (LinearEquiv.ofInjective ψ' hinj').symm)
  have he : ∀ v, ψ' (e v) = ψ v := fun v => by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
      LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  refine ⟨e, fun k v => hinj' ?_, fun X v => hinj' ?_⟩
  · rw [he, hψK, hψK', he]
  · refine harrisLie_induction (d := d) (p := fun X => ψ' (e (π X v)) = ψ' (π' X (e v)))
      (fun Y hY => ?_) (by simp) (fun Y Z hY hZ => by simp [hY, hZ])
      (fun a Y hY => by simp [hY]) X
    have h1 := hψD _ _ (isHarrisUnitaryTangent_realCurve hY) v
    have h2 := hψD' _ _ (isHarrisUnitaryTangent_realCurve hY) (e v)
    rw [he] at h2
    rw [he]
    exact h1.unique h2

omit [Fintype I] [DecidableEq I] in
/-- Operators preserving inner products preserve norms. -/
theorem norm_apply_of_inner {M : Type} [Group M] (σ : M →* (H →L[ℂ] H))
    (h : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y) (g : M) (x : H) : ‖σ g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h]

end Realization

/-! ## Occurrence in an irreducible summand of a unitary representation -/

section Occurrence

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {A M : Type} [Group A] [Group M]

/-- For a unitary representation `Rb` of `A` on `L`, an `Rb`-invariant complete subspace `P`,
a homomorphism `incl : M →* A`, a complete subspace `W` of `P` invariant under `incl(M)` and a
homomorphism `φ` from `σ.unitary` to `M`, the representation `g ↦ Rb(incl(φ g))` of
`σ.unitary` on `W`. -/
def occurrenceAction (Rb : A →* (L →L[ℂ] L)) (P : Submodule ℂ L) [CompleteSpace P]
    (hP : ∀ a, ∀ x ∈ P, Rb a x ∈ P) (incl : M →* A)
    (φ : (harrisArchimedeanInvolution n I d).unitary →* M) (W : Submodule ℂ P) [CompleteSpace W]
    (hWinv : ∀ g, ∀ x ∈ W, ((restrictAction Rb P hP).comp incl) g x ∈ W) :
    (harrisArchimedeanInvolution n I d).unitary →* (W →L[ℂ] W) :=
  (restrictAction ((restrictAction Rb P hP).comp incl) W hWinv).comp φ

omit [Fintype I] in
set_option maxHeartbeats 1000000 in
/-- Let `P` be an irreducible summand of a unitary representation `Rb` of `A`, let
`incl : M →* A` split `A` as in `exists_intertwiner_apply_ne_zero`, and let `W ≠ ⊥` be a closed
`incl(M)`-invariant subspace of `P`. Let `j = incl ∘ φ` on `σ.unitary`. An injective map
`emb : V → P` from an irreducible `(𝔤, K₀,∞)`-module, `K₀,∞`-equivariant for `Rb ∘ j` and with
derivatives `emb (π X v)` along tangent curves, yields a nonzero map `ψ : V → W` with the same
properties for `occurrenceAction`. -/
theorem exists_realization (Rb : A →* (L →L[ℂ] L))
    (hRb : ∀ a x y, inner ℂ (Rb a x) (Rb a y) = inner ℂ x y)
    (P : Submodule ℂ L) [CompleteSpace P] (hP : ∀ a, ∀ x ∈ P, Rb a x ∈ P)
    (hirrP : ∀ Q : Submodule ℂ L, Q ≤ P → IsClosed (Q : Set L) →
      (∀ a, ∀ x ∈ Q, Rb a x ∈ Q) → Q = ⊥ ∨ Q = P)
    (incl : M →* A) (hsplit : ∀ a, ∃ g c, a = incl g * c ∧ ∀ g', incl g' * c = c * incl g')
    (j : (harrisArchimedeanInvolution n I d).unitary →* A)
    (φ : (harrisArchimedeanInvolution n I d).unitary →* M) (hφ : ∀ g, incl (φ g) = j g)
    (W : Submodule ℂ P) [CompleteSpace W]
    (hWinv : ∀ g, ∀ x ∈ W, ((restrictAction Rb P hP).comp incl) g x ∈ W) (hW0 : W ≠ ⊥)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (harrisUnitaryK n I d) V)
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hirr : Langlands.Archimedean.IsIrreducibleGKModule ρ π)
    (emb : V →ₗ[ℂ] L) (hinj : Function.Injective emb) (hPe : ∀ v, emb v ∈ P)
    (hK : ∀ (k : harrisUnitaryK n I d) v, emb (ρ k v) = Rb (j k) (emb v))
    (hD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => Rb (j (c t)) (emb v)) (emb (π X v)) 0) :
    ∃ ψ : V →ₗ[ℂ] W, (∀ (k : harrisUnitaryK n I d) v,
        ψ (ρ k v) = occurrenceAction Rb P hP incl φ W hWinv k (ψ v)) ∧
      (∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
        HasDerivAt (fun t => occurrenceAction Rb P hP incl φ W hWinv (c t) (ψ v))
          (ψ (π X v)) 0) ∧ ψ ≠ 0 := by
  have := hirr.1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hx : (⟨emb v₀, hPe v₀⟩ : P) ≠ 0 := fun h =>
    hv₀ (hinj (by rw [map_zero]; exact congrArg Subtype.val h))
  obtain ⟨S, hS, hS0⟩ := exists_intertwiner_apply_ne_zero (restrictAction Rb P hP)
    (restrictAction_inner Rb P hP hRb) incl hsplit (restrictAction_irreducible Rb P hP hirrP)
    W hW0 hWinv hx
  have hS' : ∀ g, ∀ y ∈ P, (S.comp P.orthogonalProjectionOnto) ((Rb (j g) : L →ₗ[ℂ] L) y) =
      occurrenceAction Rb P hP incl φ W hWinv g ((S.comp P.orthogonalProjectionOnto) y) := by
    intro g y hy
    rw [ContinuousLinearMap.coe_coe]
    have hy' : P.orthogonalProjectionOnto y = ⟨y, hy⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
    have hRy : P.orthogonalProjectionOnto (Rb (j g) y) =
        restrictAction Rb P hP (incl (φ g)) ⟨y, hy⟩ := by
      rw [hφ]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (restrictAction Rb P hP (j g) ⟨y, hy⟩)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hRy, hy']
    exact hS (φ g) ⟨y, hy⟩
  obtain ⟨hK', hD'⟩ := realization_comp (H := W) (occurrenceAction Rb P hP incl φ W hWinv) ρ π
    (fun g => (Rb (j g) : L →ₗ[ℂ] L)) P (S.comp P.orthogonalProjectionOnto) hS' emb hPe hK hD
  refine ⟨((S.comp P.orthogonalProjectionOnto : L →L[ℂ] W) : L →ₗ[ℂ] W) ∘ₗ emb, hK', hD',
    fun h0 => hS0 ?_⟩
  have h := LinearMap.congr_fun h0 v₀
  have hp : P.orthogonalProjectionOnto (emb v₀) = ⟨emb v₀, hPe v₀⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨emb v₀, hPe v₀⟩
  change S (P.orthogonalProjectionOnto (emb v₀)) = 0 at h
  rwa [hp] at h

set_option maxHeartbeats 1000000 in
/-- **Uniqueness of the `(𝔤, K₀,∞)`-module occurring in an irreducible summand.** In the setting
of `exists_realization`, let `W` be irreducible under `incl(M)` and `φ` surjective. Two
irreducible `(𝔤, K₀,∞)`-modules embedded in `P` in this way are isomorphic, granted
`HarrisUnitaryKFiniteIrreducibilityStatement`. -/
theorem exists_gkEquiv_of_occurrence (hHC : HarrisUnitaryKFiniteIrreducibilityStatement)
    (Rb : A →* (L →L[ℂ] L)) (hRb : ∀ a x y, inner ℂ (Rb a x) (Rb a y) = inner ℂ x y)
    (P : Submodule ℂ L) [CompleteSpace P] (hP : ∀ a, ∀ x ∈ P, Rb a x ∈ P)
    (hirrP : ∀ Q : Submodule ℂ L, Q ≤ P → IsClosed (Q : Set L) →
      (∀ a, ∀ x ∈ Q, Rb a x ∈ Q) → Q = ⊥ ∨ Q = P)
    (incl : M →* A) (hsplit : ∀ a, ∃ g c, a = incl g * c ∧ ∀ g', incl g' * c = c * incl g')
    (j : (harrisArchimedeanInvolution n I d).unitary →* A)
    (φ : (harrisArchimedeanInvolution n I d).unitary →* M) (hφ : ∀ g, incl (φ g) = j g)
    (hφs : Function.Surjective φ) (W : Submodule ℂ P) [CompleteSpace W]
    (hWinv : ∀ g, ∀ x ∈ W, ((restrictAction Rb P hP).comp incl) g x ∈ W) (hW0 : W ≠ ⊥)
    (hWirr : ∀ Q : Submodule ℂ P, Q ≤ W → IsClosed (Q : Set P) →
      (∀ g, ∀ x ∈ Q, ((restrictAction Rb P hP).comp incl) g x ∈ Q) → Q = ⊥ ∨ Q = W)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (harrisUnitaryK n I d) V)
    (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hgk : (harrisUnitaryPair n I d).IsGKModule ρ π)
    (hirr : Langlands.Archimedean.IsIrreducibleGKModule ρ π)
    (emb : V →ₗ[ℂ] L) (hinj : Function.Injective emb) (hPe : ∀ v, emb v ∈ P)
    (hK : ∀ (k : harrisUnitaryK n I d) v, emb (ρ k v) = Rb (j k) (emb v))
    (hD : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => Rb (j (c t)) (emb v)) (emb (π X v)) 0)
    {V' : Type} [AddCommGroup V'] [Module ℂ V']
    (ρ' : Representation ℂ (harrisUnitaryK n I d) V')
    (π' : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V')
    (hgk' : (harrisUnitaryPair n I d).IsGKModule ρ' π')
    (hirr' : Langlands.Archimedean.IsIrreducibleGKModule ρ' π')
    (emb' : V' →ₗ[ℂ] L) (hinj' : Function.Injective emb') (hPe' : ∀ v, emb' v ∈ P)
    (hK' : ∀ (k : harrisUnitaryK n I d) v, emb' (ρ' k v) = Rb (j k) (emb' v))
    (hD' : ∀ c X, IsHarrisUnitaryTangent c X → ∀ v,
      HasDerivAt (fun t => Rb (j (c t)) (emb' v)) (emb' (π' X v)) 0) :
    ∃ e : V ≃ₗ[ℂ] V', (∀ (k : harrisUnitaryK n I d) v, e (ρ k v) = ρ' k (e v)) ∧
      ∀ X v, e (π X v) = π' X (e v) := by
  have hτinner : ∀ g x y, inner ℂ (occurrenceAction Rb P hP incl φ W hWinv g x)
      (occurrenceAction Rb P hP incl φ W hWinv g y) = inner ℂ x y := fun g =>
    restrictAction_inner ((restrictAction Rb P hP).comp incl) W hWinv
      (fun a => restrictAction_inner Rb P hP hRb (incl a)) (φ g)
  have hτirr : ∀ Q : Submodule ℂ W, IsClosed (Q : Set W) →
      (∀ g, ∀ x ∈ Q, occurrenceAction Rb P hP incl φ W hWinv g x ∈ Q) → Q = ⊥ ∨ Q = ⊤ :=
    fun Q hQcl hQinv =>
      restrictAction_irreducible ((restrictAction Rb P hP).comp incl) W hWinv hWirr Q hQcl
        fun a x hx => by
          obtain ⟨g, rfl⟩ := hφs a
          exact hQinv g x hx
  obtain ⟨ψ, hψK, hψD, hψ0⟩ := exists_realization Rb hRb P hP hirrP incl hsplit j φ hφ W hWinv
    hW0 ρ π hirr emb hinj hPe hK hD
  obtain ⟨ψ', hψK', hψD', hψ0'⟩ := exists_realization Rb hRb P hP hirrP incl hsplit j φ hφ W
    hWinv hW0 ρ' π' hirr' emb' hinj' hPe' hK' hD'
  have hτc : ∀ x, Continuous fun g => occurrenceAction Rb P hP incl φ W hWinv g x := by
    obtain ⟨v₀, hv₀⟩ : ∃ v, ψ v ≠ 0 := by
      by_contra h
      exact hψ0 (LinearMap.ext fun v => not_not.mp fun hv => h ⟨v, hv⟩)
    exact continuous_orbit_of_continuousAt_one (H := W) (occurrenceAction Rb P hP incl φ W hWinv)
      (norm_apply_of_inner (H := W) (occurrenceAction Rb P hP incl φ W hWinv) hτinner) hτirr hv₀
      (continuousAt_one_of_tangent_zero
        (fun g => occurrenceAction Rb P hP incl φ W hWinv g (ψ v₀))
        fun c hc => (hψD c 0 hc v₀).continuousAt)
  exact exists_gkEquiv_of_realizations (H := W) (occurrenceAction Rb P hP incl φ W hWinv) ρ π hHC
    hτinner hτc hτirr hgk hirr ψ hψK hψD hψ0
    ρ' π' hgk' hirr' ψ' hψK' hψD' hψ0'

end Occurrence

end Langlands.Shimura.ArchimedeanConstituent

/-! ## The reduction -/

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CentralSimpleUnitaryData

open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
  Langlands.Global.AdelicGroupPoints Langlands.Shimura.ArchimedeanConstituent
  Langlands.TraceFormula.IsotypicTrace
open Langlands.TraceFormula.L2Factorization (Rb inner_Rb continuous_αinf)
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {m : ℕ} (D : CentralSimpleUnitaryData E K A m)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution m Φ)

/-- **Reduction of the uniqueness of the archimedean constituent to Harish-Chandra's
irreducibility theorem.** `HarrisUnitaryKFiniteIrreducibilityStatement` implies
`ClosedIrreducibleArchimedeanConstituentUniquenessStatement D C`. -/
def ClosedIrreducibleArchimedeanConstituentReductionStatement : Prop :=
  HarrisUnitaryKFiniteIrreducibilityStatement →
    D.ClosedIrreducibleArchimedeanConstituentUniquenessStatement C

/-- The archimedean component of `unitaryArchimedeanAdelic` determines it. -/
theorem ofInfinite_infinite_unitaryArchimedeanAdelic
    (g : (harrisArchimedeanInvolution m (E →+* ℝ) C.distinguished).unitary) :
    (ofInfinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom
        ((infinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom.comp
          (D.unitaryArchimedeanAdelic C) g) = D.unitaryArchimedeanAdelic C g :=
  ofInfinite_infinite_ofPlace_inl _ _ _

/-- Every archimedean point of `G₀(𝔸)` is the archimedean component of a point of the matrix
model `σ.unitary`. -/
theorem infinite_comp_unitaryArchimedeanAdelic_surjective :
    Function.Surjective ((infinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom.comp
      (D.unitaryArchimedeanAdelic C)) := fun y => by
  obtain ⟨z, hz⟩ := exists_ofPlace_eq_ofInfinite D.rationalUnitaryGroupScheme y
  refine ⟨D.unitaryArchimedeanChartEquiv C z, ?_⟩
  change infinite ℚ _ (ofPlace ℚ _ _
    ((D.unitaryArchimedeanChartEquiv C).symm (D.unitaryArchimedeanChartEquiv C z))) = y
  rw [MulEquiv.symm_apply_apply, hz, infinite_ofInfinite]

/-- The conditional uniqueness theorem for the canonical adelic `L²` representation. -/
theorem closedIrreducibleArchimedeanConstituentReduction :
    D.ClosedIrreducibleArchimedeanConstituentReductionStatement C := by
  intro hHC hCST hG₀ T₀ hT V _ _ ρ π emb V' _ _ ρ' π' emb' hgk hirr hemb hgk' hirr' hemb'
  have hP : ∀ a, ∀ x ∈ T₀.toSubmodule, Rb ℚ D.rationalUnitaryGroupScheme hG₀ a x ∈ T₀.toSubmodule :=
    fun a x hx => T₀.apply_mem_toSubmodule a hx
  have : CompleteSpace T₀.toSubmodule := hT.2.1.completeSpace_coe
  have : Nontrivial T₀.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hT.1
  have hirrP : ∀ Q : Submodule ℂ (MeasureTheory.Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme)),
      Q ≤ T₀.toSubmodule →
      IsClosed (Q : Set (MeasureTheory.Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme))) →
      (∀ a, ∀ x ∈ Q, Rb ℚ D.rationalUnitaryGroupScheme hG₀ a x ∈ Q) → Q = ⊥ ∨ Q = T₀.toSubmodule :=
    fun Q hQP hQcl hQinv => hT.2.2 ⟨Q, fun g v hv => hQinv g v hv⟩ hQP hQcl
  have hcont : ∀ x, Continuous fun g => restrictAction (Rb ℚ D.rationalUnitaryGroupScheme hG₀)
      T₀.toSubmodule hP ((ofInfinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom g) x := by
    intro x
    have h := continuous_αinf ℚ D.rationalUnitaryGroupScheme hG₀
      (x : MeasureTheory.Lp ℂ 2 (canonicalMeasure ℚ D.rationalUnitaryGroupScheme))
    refine continuous_induced_rng.2 (h.congr fun g => ?_)
    exact (restrictAction_apply _ _ hP _ x).symm
  obtain ⟨W, hW0, hWcl, hWinv, hWirr⟩ := Langlands.infiniteFactorOccurrence ℚ
    D.rationalUnitaryGroupScheme hG₀ _ T₀.toSubmodule
    (restrictAction (Rb ℚ D.rationalUnitaryGroupScheme hG₀) T₀.toSubmodule hP)
    (ofInfinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom
    (restrictAction_inner _ _ hP (inner_Rb ℚ D.rationalUnitaryGroupScheme hG₀)) hcont
    (Langlands.TraceFormula.RestrictedTensor.exists_ofInfinite_split (G := D.rationalUnitaryGroupScheme))
    (restrictAction_irreducible _ _ hP hirrP)
  have : CompleteSpace W := hWcl.completeSpace_coe
  exact exists_gkEquiv_of_occurrence hHC (Rb ℚ D.rationalUnitaryGroupScheme hG₀)
    (inner_Rb ℚ D.rationalUnitaryGroupScheme hG₀) T₀.toSubmodule hP hirrP
    (ofInfinite ℚ D.rationalUnitaryGroupScheme).toMonoidHom
    (Langlands.TraceFormula.RestrictedTensor.exists_ofInfinite_split (G := D.rationalUnitaryGroupScheme)) (D.unitaryArchimedeanAdelic C)
    _ (ofInfinite_infinite_unitaryArchimedeanAdelic D C)
    (infinite_comp_unitaryArchimedeanAdelic_surjective D C) W hWinv hW0 hWirr
    ρ π hgk hirr emb hemb.1 hemb.2.1 hemb.2.2.1 hemb.2.2.2
    ρ' π' hgk' hirr' emb' hemb'.1 hemb'.2.1 hemb'.2.2.1 hemb'.2.2.2

end CentralSimpleUnitaryData

end Langlands.Shimura
