import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeKeys
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableRefinement

/-!
# Holomorphy of the steps from `A₃` to `A₂` on the refined segment list (MW §I.11)

On the flattened list of square-integrable factors of `π'`, the operators that carry the order
`(i, c, l)` (the image of `w'`) to the order `(i, k_i - c, l)` (the image of `w w'`) through the
refined segment list are holomorphic. At each inversion, the two keys have the same original
segment index `i` and copy indices `c < c'`. The real parameter difference
`c' - c + v_{i,l} - v_{i,l'}` is positive under the half-unit bounds.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 400000 in
/-- If `ρ f = g` and every pair `x, x'` listed in the order `f x < f x'` and in the reverse order
by `g` satisfies `-1 < Re(z_x - z_{x'})`, then `N(ρ, fZ, fz)` is holomorphic for
square-integrable blocks. -/
theorem normalizedHolomorphic_of_arrangements
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (z : Fin B.length → ℂ) (f g ρ : Equiv.Perm (Fin B.length)) (hρ : ρ * f = g)
    (h : ∀ x x', f x < f x' → g x' < g x → -1 < (z x - z x').re) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape B f) ρ (permutedBlocks f Z)
      (permutedParameter f z) := by
  refine normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν (permutedBlocks f Z)
    (fun a => hZ (f⁻¹ a)) ρ (permutedParameter f z) fun ij hij => ?_
  replace hij := (mem_permutationInversions_iff (n := (permutedShape B f).length) ρ ij).mp hij
  have e₁ : f (f⁻¹ ij.1) = ij.1 := f.apply_symm_apply ij.1
  have e₂ : f (f⁻¹ ij.2) = ij.2 := f.apply_symm_apply ij.2
  have g₁ : g (f⁻¹ ij.1) = ρ ij.1 := by rw [← hρ, Equiv.Perm.mul_apply, e₁]
  have g₂ : g (f⁻¹ ij.2) = ρ ij.2 := by rw [← hρ, Equiv.Perm.mul_apply, e₂]
  exact h (f⁻¹ ij.1) (f⁻¹ ij.2) (by rw [e₁, e₂]; exact hij.1) (by rw [g₁, g₂]; exact hij.2)

set_option maxHeartbeats 400000 in
/-- If every pair `a < b` of the refined parameter has real difference greater than `-1`
(`refinedParameter_neg_one_lt`), every `N(ρ, Z, t)` on square-integrable blocks is
holomorphic at the refined parameter `t`. -/
theorem refinedParameter_normalizedHolomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (S : BlockRefinement B)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData (B.flatten S))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (S i).length → ℝ) (ε : ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (s : Fin B.length → ℂ) (hs : ∀ i j : Fin B.length, i < j → -ε < (s i - s j).re)
    (ρ : Equiv.Perm (Fin (B.flatten S).length)) :
    IsNormalizedHolomorphicAt F ψ ν ρ Z (refinedParameter B S v s) :=
  normalizedHolomorphic_of_neg_one_lt hcoc htemp ψ ν Z hZ ρ _ fun ij hij =>
    refinedParameter_neg_one_lt S v ε hv s hs ij.1 ij.2
      ((mem_permutationInversions_iff (n := _) ρ ij).mp hij).1

variable {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
  (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))

/-- The parameter of the refined block with key `(i, l, c)`: `k_i / 2 - c + t_i + v_{i,l}`. -/
theorem flatSegment_refinedParameter (v : ∀ i, Fin (len i) → ℝ) (t : Fin m → ℂ)
    (x : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) x =
      (((k (flatSegmentKey n k len n' hsum w' x).1 : ℝ) / 2 -
          ((flatSegmentKey n k len n' hsum w' x).2.2 : ℕ) : ℝ) : ℂ) +
        t (flatSegmentKey n k len n' hsum w' x).1 +
        (v (flatSegmentKey n k len n' hsum w' x).1 (flatSegmentKey n k len n' hsum w' x).2.1 : ℂ) := by
  obtain ⟨q, rfl⟩ := flatSegment_exists_flatten n k len n' hsum w' x
  rw [flatSegmentKey_flatten]
  exact (congrArg (fun X : Σ j : Fin (permutedShape (segmentShape n k) w'⁻¹).length,
      Fin (permutedSegmentRefinement n k len n' hsum w' j).length =>
      permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) X.1 +
        (v ((segmentShapePosition n k).symm (w' X.1)).1 X.2 : ℂ))
    (((permutedShape (segmentShape n k) w'⁻¹).flattenBlockEquiv _).symm_apply_apply q)).trans rfl

/-- Two blocks of the same original segment with copy indices `c < c'` have real parameter
difference `c' - c + v_{i,l} - v_{i,l'}`, which is positive under the half-unit bounds and
hence greater than `-1`. -/
theorem flatSegment_refinedParameter_neg_one_lt (v : ∀ i, Fin (len i) → ℝ)
    (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ)
    (x x' : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length)
    (h : (flatSegmentKey n k len n' hsum w' x).1 = (flatSegmentKey n k len n' hsum w' x').1 ∧
      (flatSegmentKey n k len n' hsum w' x).2.2.val <
        (flatSegmentKey n k len n' hsum w' x').2.2.val) :
    -1 < (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) x -
      refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) x').re := by
  rw [flatSegment_refinedParameter, flatSegment_refinedParameter]
  generalize flatSegmentKey n k len n' hsum w' x = κ at h ⊢
  generalize flatSegmentKey n k len n' hsum w' x' = κ' at h ⊢
  obtain ⟨i, l, c⟩ := κ
  obtain ⟨i', l', c'⟩ := κ'
  obtain ⟨hi, hc⟩ := h
  dsimp only at hi hc ⊢
  subst hi
  have hc' : (c : ℕ) + 1 ≤ (c' : ℕ) := hc
  have hcr : ((c : ℕ) : ℝ) + 1 ≤ ((c' : ℕ) : ℝ) := by exact_mod_cast hc'
  have h₁ := abs_lt.mp (hv i l)
  have h₂ := abs_lt.mp (hv i l')
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- MW's `v` (printed p. 642), on the flattened list: from the order `(i, c, l)` of the move by `w'`
to the order `(i, l, c)` of the refined segment list. -/
def flatSegmentRegrouping : Equiv.Perm (Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :=
  (flatSegmentArrangement n k len n' hsum w') * (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w')⁻¹

/-- MW's `τ`, with `τ μ v = w` (printed p. 642), on the flattened list: from the order
`(i, l, k_i - c)` to the order `(i, k_i - c, l)` of the move by `w w'`. -/
def flatSegmentUngrouping : Equiv.Perm (Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :=
  (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') (segmentShapeReversal n k * w')) * ((flatSegmentReversal n k len n' hsum w') * (flatSegmentArrangement n k len n' hsum w'))⁻¹

set_option maxHeartbeats 400000 in
/-- `N(α, μZ, μz)` is holomorphic, `μ` the move by `w'`. -/
theorem flatSegmentRegrouping_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w'))
      (flatSegmentRegrouping n k len n' hsum w') (permutedBlocks (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w') Z)
      (permutedParameter (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w') (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) :=
  normalizedHolomorphic_of_arrangements hcoc htemp ψ ν Z hZ _ _ _ _
    (inv_mul_cancel_right _ _) fun x x' h₁ h₂ =>
      flatSegment_refinedParameter_neg_one_lt n k len n' hsum w' v hv t x x'
        (flatSegment_inversion_move_arrangement n k len n' hsum w' x x' h₁ h₂)

set_option maxHeartbeats 400000 in
/-- `N(γ β, y₁Z, y₁z)` is holomorphic. -/
theorem flatSegmentUngrouping_reversal_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (flatSegmentArrangement n k len n' hsum w'))
      (flatSegmentUngrouping n k len n' hsum w' * (flatSegmentReversal n k len n' hsum w')) (permutedBlocks (flatSegmentArrangement n k len n' hsum w') Z)
      (permutedParameter (flatSegmentArrangement n k len n' hsum w') (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) :=
  normalizedHolomorphic_of_arrangements hcoc htemp ψ ν Z hZ _ _ (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') (segmentShapeReversal n k * w')) _
    (by rw [flatSegmentUngrouping]; group) fun x x' h₁ h₂ =>
      flatSegment_refinedParameter_neg_one_lt n k len n' hsum w' v hv t x x'
        (flatSegment_inversion_arrangement_reverseMove n k len n' hsum w' x x' h₁ h₂)

set_option maxHeartbeats 400000 in
/-- `N(β, y₁Z, y₁z)` is holomorphic, `β` the reversal of the refined segment list. -/
theorem flatSegmentReversal_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (flatSegmentArrangement n k len n' hsum w'))
      (flatSegmentReversal n k len n' hsum w') (permutedBlocks (flatSegmentArrangement n k len n' hsum w') Z) (permutedParameter (flatSegmentArrangement n k len n' hsum w') (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) :=
  normalizedHolomorphic_of_arrangements hcoc htemp ψ ν Z hZ _ _ ((flatSegmentReversal n k len n' hsum w') * (flatSegmentArrangement n k len n' hsum w')) _ rfl
    fun x x' h₁ h₂ =>
      flatSegment_refinedParameter_neg_one_lt n k len n' hsum w' v hv t x x'
        (flatSegment_inversion_arrangement_reversal n k len n' hsum w' x x' h₁ h₂)

set_option maxHeartbeats 400000 in
/-- `N(γ, β y₁ Z, β y₁ z)` is holomorphic. -/
theorem flatSegmentUngrouping_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape (permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (flatSegmentArrangement n k len n' hsum w')) (flatSegmentReversal n k len n' hsum w'))
      (flatSegmentUngrouping n k len n' hsum w')
      (permutedBlocks (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (flatSegmentArrangement n k len n' hsum w')) (flatSegmentReversal n k len n' hsum w') (permutedBlocks (flatSegmentArrangement n k len n' hsum w') Z))
      (permutedParameter (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (flatSegmentArrangement n k len n' hsum w')) (flatSegmentReversal n k len n' hsum w') (permutedParameter (flatSegmentArrangement n k len n' hsum w') (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))))) :=
  normalizedHolomorphic_of_arrangements hcoc htemp ψ ν Z hZ _ ((flatSegmentReversal n k len n' hsum w') * (flatSegmentArrangement n k len n' hsum w')) (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') (segmentShapeReversal n k * w')) _
    (inv_mul_cancel_right _ _) fun x x' h₁ h₂ =>
      flatSegment_refinedParameter_neg_one_lt n k len n' hsum w' v hv t x x'
        (flatSegment_inversion_reversal_reverseMove n k len n' hsum w' x x' h₁ h₂)

set_option maxHeartbeats 400000 in
/-- `N(μ₃ μ⁻¹, μZ, μz)` is holomorphic, `μ` and `μ₃` the moves by `w'` and `w w'`. -/
theorem flatSegmentMove_reversal_holomorphic
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (Z : Blocks.{uF, max uF uV} F.canonicalTopologicalData ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')))
    (hZ : ∀ a, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (Z a).representation ∧ (Z a).IsAdmissible ∧
        IsUnitarizable (Z a).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (Z a).representation)
    (v : ∀ i, Fin (len i) → ℝ) (hv : ∀ i l, |v i l| < 1 / 2) (t : Fin m → ℂ) :
    IsNormalizedHolomorphicAt F ψ ν (B := permutedShape ((permutedShape (segmentShape n k) w'⁻¹).flatten (permutedSegmentRefinement n k len n' hsum w')) (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w'))
      (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') (segmentShapeReversal n k * w') *
        (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w')⁻¹)
      (permutedBlocks (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w') Z)
      (permutedParameter (refinedPermutation _ (permutedSegmentRefinement n k len n' hsum w') w') (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))) :=
  normalizedHolomorphic_of_arrangements hcoc htemp ψ ν Z hZ _ _ _ _
    (inv_mul_cancel_right _ _) fun x x' h₁ h₂ =>
      flatSegment_refinedParameter_neg_one_lt n k len n' hsum w' v hv t x x'
        (flatSegment_inversion_move_reverseMove n k len n' hsum w' x x' h₁ h₂)

end Langlands.NormalizedIntertwining
