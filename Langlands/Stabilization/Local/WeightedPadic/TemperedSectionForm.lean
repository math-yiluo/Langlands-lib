import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionIntegral

/-! # One positive form for ordinary translation and the twisting operator -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise NNReal ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {L : SourceLevi X M} {e : HeightImage M.α ≃+ Λ} {τ : TemperedOmega.{u} M}
  (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)}

local notation "G₀" => rationalPoints X.G
local notation "V₀" => (sections L e τ 0)
local notation "α₀" => rationalPoints.mapEquiv X.α

private theorem cutoff (L : SourceLevi X M) :
    ∃ C : G₀ → ℂ, Continuous C ∧ HasCompactSupport C ∧ C 1 = 1 ∧
      (∀ x, C x = 0 ∨ C x = 1) ∧ ∀ x (k : L.L.chart.K), C (x * k.val) = C x := by
  obtain ⟨J, hJ, _⟩ :=
    ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G₀).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 Set.univ Filter.univ_mem
  let S := (J : Set G₀) * (L.L.chart.K : Set G₀)
  have hc : IsCompact S := hJ.mul L.L.chart.compact
  have ho : IsClopen S := ⟨hc.isClosed, J.isOpen.mul_right⟩
  let C := (1 : LocallyConstant G₀ ℂ).indicator ho
  have h (x : G₀) : C x = if x ∈ S then 1 else 0 := by
    by_cases hx : x ∈ S
    · simp [C, LocallyConstant.indicator_of_mem _ _ hx, hx]
    · simp [C, LocallyConstant.indicator_of_notMem _ _ hx, hx]
  have hs (x : G₀) (hx : x ∈ S) (k : L.L.chart.K) : x * k.val ∈ S := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨a, ha, _, L.L.chart.K.mul_mem hb k.property, (mul_assoc _ _ _).symm⟩
  refine ⟨C, C.continuous, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    exact by_contra fun hn => hx (by simp [h x, hn])
  · have h1 : (1 : G₀) ∈ S := ⟨1, J.one_mem, 1, L.L.chart.K.one_mem, one_mul _⟩
    simp [h 1, h1]
  · intro x
    rw [h]
    split <;> simp
  · intro x k
    have he : x * k.val ∈ S ↔ x ∈ S := ⟨fun hx => by simpa using hs _ hx k⁻¹, fun hx => hs _ hx k⟩
    rw [h, h, he]

private theorem remove_phase (z : ℂ) (x : Λ) (ν : RealTorus Λ) :
    conj (z * phase x ν) * (z * phase x ν) = conj z * z := by
  have hn : ‖phase x ν‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [Complex.conj_mul', Complex.conj_mul', norm_mul, hn, mul_one]

variable (ν : RealTorus Λ) (b : InvariantPositiveForm τ.π.representation)

private def pair (v w : V₀) (x : G₀) : ℂ :=
  b.inner ((R ν v).val x) ((R ν w).val x)

private theorem continuous_pair (v w : V₀) : Continuous (pair R ν b v w) :=
  (((R ν v).property.1.prodMk (R ν w).property.1).comp
    (fun q => b.inner q.1 q.2)).continuous

private theorem pair_ordinary (v w : V₀) (m : rationalPoints M.G) (a : L.L.chart.U)
    (k : L.L.chart.K) :
    pair R ν b v w (L.L.chart.i m * (a.val * k.val)) =
      ((L.L.chart.root m / L.L.chart.root 1 : ℝ≥0) : ℂ) ^ 2 * pair R ν b v w k.val := by
  let : InnerProductSpace.Core ℂ τ.π := b.toInnerProductCore
  unfold pair
  rw [← mul_assoc, (R ν v).property.2, (R ν w).property.2, b.smul_left,
    InnerProductSpace.Core.inner_smul_right, b.invariant, ← mul_assoc]
  rw [inducingFactor, remove_phase]
  simp [pow_two]

variable {R}

private theorem pair_twisted (hX : AdmissibleCharacter X) (hP : Induces L e τ R P)
    (hb : ∀ v w, b.inner (τ.A v) (τ.A w) = b.inner v w)
    (v w : V₀) (d : G₀) (m : rationalPoints M.G) (a : L.L.chart.U) (k : L.L.chart.K) :
    pair R ν b (P.ρ ν d (P.origin ν v)) (P.ρ ν d (P.origin ν w))
      (L.L.chart.j m * α₀ (a.val * k.val) * d⁻¹) =
      (L.L.chart.root m : ℂ) ^ 2 * pair R ν b v w k.val := by
  let : InnerProductSpace.Core ℂ τ.π := b.toInnerProductCore
  have h (f : V₀) : (R ν f).val (a.val * k.val) = (R ν f).val k.val := by
    have h1 : (L.L.chart.root 1 : ℂ) ≠ 0 := by exact_mod_cast (L.L.chart.positive 1).ne'
    have h0 : (twistedHeight M.α).height 1 = 0 := by simpa using (twistedHeight_mul M.α 1 1).symm
    simpa [inducingFactor, h0, phase, h1] using (R ν f).property.2 1 a k.val
  have he : L.L.chart.j m * α₀ (a.val * k.val) * d⁻¹ * d =
      (rationalTwist X.α).right (L.L.chart.j m) (a.val * k.val) := by
    rw [inv_mul_cancel_right]
    rfl
  unfold pair
  rw [hP.2 ν d v _ m _ he, hP.2 ν d w _ m _ he, h v, h w, b.smul_left,
    InnerProductSpace.Core.inner_smul_right, b.invariant, hb, ← mul_assoc, remove_phase, map_mul,
    Complex.conj_ofReal]
  have ho := Complex.conj_mul' (X.D.ω (a.val * k.val) : ℂ)
  rw [hX.1, Complex.ofReal_one, one_pow] at ho
  conv_rhs => rw [← one_mul ((L.L.chart.root m : ℂ) ^ 2), ← ho]
  ring

variable [CharZero F]

/-- A compactly supported integral detects nonzero sections by translation.
The two chart formulas make the form invariant also at the twisted origin. -/
theorem common_form (hX : AdmissibleCharacter X) (hP : Induces L e τ R P)
    (hs : Function.Surjective (P.origin ν)) :
    ∃ B : InvariantPositiveForm (P.ρ ν),
      ∀ v w, B.inner (P.origin ν v) (P.origin ν w) = B.inner v w := by
  obtain ⟨b, hb⟩ := τ.unitary
  obtain ⟨C, hc, hsupp, h1, hval, hK⟩ := cutoff L
  let f := fun (v w : V₀) (x : G₀) => C x * pair R ν b v w x
  have hcont (v w : V₀) : Continuous (f v w) := hc.mul (continuous_pair R ν b v w)
  have hint (v w : V₀) : Integrable (f v w) X.D.dg :=
    (hcont v w).integrable_of_hasCompactSupport (hsupp.mul_right (f' := pair R ν b v w))
  let H := fun (v w : V₀) => ∫ x, f v w x ∂X.D.dg
  have htw (d : G₀) (v w : V₀) :
      H (P.ρ ν d (P.origin ν v)) (P.ρ ν d (P.origin ν w)) = H v w :=
    compare_integrals L C hc hK (pair R ν b v w) (pair R ν b _ _) (hint v w) (hint _ _) d
      (pair_ordinary R ν b v w) (pair_twisted ν b hX hP hb v w d)
  have hB (v w : V₀) : H (P.origin ν v) (P.origin ν w) = H v w := by
    simpa only [map_one, Module.End.one_apply] using htw 1 v w
  have hinv (d : G₀) (v w : V₀) : H (P.ρ ν d v) (P.ρ ν d w) = H v w := by
    obtain ⟨v, rfl⟩ := hs v
    obtain ⟨w, rfl⟩ := hs w
    exact (htw d v w).trans (hB v w).symm
  have hn (v : V₀) (x : G₀) : 0 ≤ (f v v x).re := by
    unfold f pair
    rcases hval x with h | h
    · simp [h]
    · rw [h, one_mul]; exact b.re_inner_nonneg _
  refine ⟨{ inner := H
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_
            invariant := hinv }, hB⟩
  · intro v w
    unfold H
    rw [← integral_conj]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [f, pair]
    rw [map_mul, b.conj_inner_symm]
    rcases hval x with h | h <;> simp [h]
  · intro v
    unfold H
    rw [← integral_re (hint v v)]
    exact integral_nonneg (hn v)
  · intro v w t
    unfold H
    rw [← integral_add (hint v t) (hint w t)]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [f, pair, map_add, Submodule.coe_add, Pi.add_apply, b.add_left, mul_add]
  · intro v w c
    unfold H
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [f, pair, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, b.smul_left]
    exact mul_left_comm _ _ _
  · intro v hv
    apply (R ν).injective
    rw [map_zero]
    apply Subtype.ext
    funext d
    change (R ν v).val d = 0
    by_contra hne
    let w := P.ρ ν d v
    have hw : (R ν w).val 1 ≠ 0 := by simpa only [w, hP.1, one_mul] using hne
    let : InnerProductSpace.Core ℂ τ.π := b.toInnerProductCore
    have hpos : 0 < (f w w 1).re := by
      unfold f pair
      rw [h1, one_mul]
      exact lt_of_le_of_ne (b.re_inner_nonneg _)
        (fun hz => hw ((InnerProductSpace.Core.normSq_eq_zero (𝕜 := ℂ)).mp hz.symm))
    have hlt : 0 < ∫ x, (f w w x).re ∂X.D.dg := by
      rw [integral_pos_iff_support_of_nonneg (hn w) (hint w w).re]
      have hopen : IsOpen {x | 0 < (f w w x).re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp (hcont w w))
      exact (hopen.measure_pos X.D.dg ⟨1, hpos⟩).trans_le (measure_mono fun x hx => ne_of_gt hx)
    apply hlt.ne'
    change (∫ x, RCLike.re (f w w x) ∂X.D.dg) = 0
    rw [integral_re (hint w w)]
    have hz : H w w = 0 := (hinv d v v).trans hv
    unfold H at hz
    rw [hz, map_zero]

end Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
