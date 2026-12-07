import Langlands.Representation.NormalizedIntertwining.GenericSegmentRange
import Langlands.Representation.NormalizedIntertwining.SquareIntegrableRefinement
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-!
# The square-integrable segment diagram on the refined segment list (MW §I.11)

The refined segment list of `GenericSegmentRangeKeys` is itself a segment list: its segments
are the pairs `(i, l)`, numbered consecutively, of length `k_i + 1`, with the
square-integrable representation `δ_{i,l}` and the parameter `t_i + v_{i,l}`. This module
identifies the data of the square-integrable segment diagram for this list with the flattened
list `π'` and its parameter, and transports the image comparison
`squareIntegrableSegment_chainRangeLe` to the permutations `y₁` and `w` on the flattened
list.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- Block shapes with the same length and the same sizes (after the cast) have the same rank
and are heterogeneously equal. -/
theorem blockShape_eq_heq {N N' : ℕ} (B : BlockShape N) (B' : BlockShape N')
    (hl : B.length = B'.length) (hs : ∀ i, B'.size (Fin.cast hl i) = B.size i) :
    N = N' ∧ HEq B B' := by
  obtain ⟨L, s, hp, hsum⟩ := B
  obtain ⟨L', s', hp', hsum'⟩ := B'
  dsimp only at hl hs
  subst hl
  have hss : s' = s := funext fun i => by simpa using hs i
  subst hss hsum hsum'
  exact ⟨rfl, HEq.rfl⟩

section Blocks

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Block families on heterogeneously equal shapes are heterogeneously equal when their blocks
are. -/
theorem heq_blocks_of_heq_shape {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B') (hl : B.length = B'.length)
    (π : Blocks.{uF, uV} T B) (π' : Blocks.{uF, uV} T B')
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast hl i))) : HEq π π' := by
  subst hN
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

end Blocks

variable {m : ℕ} (n k len : Fin m → ℕ) (n' : ∀ i, Fin (len i) → ℕ)
  (hsum : ∀ i, ∑ l, (n' i l + 1) = n i + 1) (w' : Equiv.Perm (Fin (segmentShape n k).length))

/-! ### The refined segment list as a segment list -/

/-- The index `n'_{i,l}` of the refined segment `(i, l)` at its consecutive position.
Each block of this segment has size `refinedSegmentRank len n' q + 1`. -/
def refinedSegmentRank (q : Fin (∑ i, len i)) : ℕ :=
  n' (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2

/-- The parameters `t_i + v_{i,l}` of the refined segments `(i, l)`. -/
def refinedSegmentShift (v : ∀ i, Fin (len i) → ℝ) (t : Fin m → ℂ) (q : Fin (∑ i, len i)) :
    ℂ :=
  t (finSigmaFinEquiv.symm q).1 + (v (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 : ℂ)

/-- The permutation playing the role of `w'` in `SquareIntegrableSegmentDiagramStatement` for the
refined segment list: the block of the flattened list `π'` with key
`(i, l, c)` is the block of the refined segment list with the same key. -/
def refinedSegmentMove : Equiv.Perm (Fin (∑ q, (refinedSegmentLength k len q + 1))) :=
  (finCongr (flatSegment_length_eq n k len n' hsum w').symm).trans
    ((flatSegmentKey n k len n' hsum w').trans (refinedSegmentKey k len).symm)

theorem refinedSegmentKey_refinedSegmentMove (y : Fin (∑ q, (refinedSegmentLength k len q + 1))) :
    refinedSegmentKey k len (refinedSegmentMove n k len n' hsum w' y) =
      flatSegmentKey n k len n' hsum w' (Fin.cast (flatSegment_length_eq n k len n' hsum w').symm y) :=
  Equiv.apply_symm_apply _ _

/-- The size of the block with key `(i, l, c)` of the flattened list is `n'_{i,l} + 1`. -/
theorem flatSegment_size
    (x : Fin ((permutedShape (segmentShape n k) w'⁻¹).flatten
      (permutedSegmentRefinement n k len n' hsum w')).length) :
    ((permutedShape (segmentShape n k) w'⁻¹).flatten
        (permutedSegmentRefinement n k len n' hsum w')).size x =
      n' (flatSegmentKey n k len n' hsum w' x).1 (flatSegmentKey n k len n' hsum w' x).2.1 + 1 :=
  rfl

/-- The permuted refined segment shape is the flattened shape of `π'`. -/
theorem refinedSegment_shape_heq :
    (∑ q, (refinedSegmentLength k len q + 1) * (refinedSegmentRank len n' q + 1)) =
        ∑ i, (k i + 1) * (n i + 1) ∧
      HEq (permutedShape (segmentShape (refinedSegmentRank len n') (refinedSegmentLength k len))
          (refinedSegmentMove n k len n' hsum w')⁻¹)
        ((permutedShape (segmentShape n k) w'⁻¹).flatten
          (permutedSegmentRefinement n k len n' hsum w')) := by
  refine blockShape_eq_heq _ _ (flatSegment_length_eq n k len n' hsum w').symm fun y => ?_
  exact (congrArg (fun κ : SegmentKey k len => n' κ.1 κ.2.1 + 1)
    (refinedSegmentKey_refinedSegmentMove n k len n' hsum w' y)).symm

/-- The parameter of the block of the refined segment list at the position of the block with
key `(i, l, c)` of the flattened list is the refined parameter `k_i / 2 - c + t_i + v_{i,l}`
of that block. -/
theorem refinedSegment_parameter_eq (v : ∀ i, Fin (len i) → ℝ) (t : Fin m → ℂ)
    (y : Fin (∑ q, (refinedSegmentLength k len q + 1))) :
    refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))
        (Fin.cast (flatSegment_length_eq n k len n' hsum w').symm y) =
      permutedParameter
        (B := segmentShape (refinedSegmentRank len n') (refinedSegmentLength k len))
        (refinedSegmentMove n k len n' hsum w')⁻¹
        (segmentParameter (refinedSegmentLength k len) (refinedSegmentShift len v t)) y :=
  (flatSegment_refinedParameter n k len n' hsum w' v t _).trans
    ((congrArg (fun κ : SegmentKey k len =>
        (((k κ.1 : ℝ) / 2 - (κ.2.2 : ℕ) : ℝ) : ℂ) + t κ.1 + (v κ.1 κ.2.1 : ℂ))
      (refinedSegmentKey_refinedSegmentMove n k len n' hsum w' y).symm).trans
      (add_assoc _ _ _))

theorem refinedSegment_parameter_heq (v : ∀ i, Fin (len i) → ℝ) (t : Fin m → ℂ) :
    HEq (permutedParameter
        (B := segmentShape (refinedSegmentRank len n') (refinedSegmentLength k len))
        (refinedSegmentMove n k len n' hsum w')⁻¹
        (segmentParameter (refinedSegmentLength k len) (refinedSegmentShift len v t)))
      (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t))) :=
  heq_parameter_of_eq (flatSegment_length_eq n k len n' hsum w').symm _ _
    (refinedSegment_parameter_eq n k len n' hsum w' v t)

/-- The move of the refined segment list is `y₁` on the flattened list. -/
theorem refinedSegmentMove_heq :
    HEq (refinedSegmentMove n k len n' hsum w') (flatSegmentArrangement n k len n' hsum w') :=
  heq_perm_of_val (flatSegment_length_eq n k len n' hsum w').symm _ _ fun _ => rfl

/-- The segment reversal of the refined segment list gives `flatSegmentReversal` on the
flattened list. -/
theorem refinedSegmentReversal_heq :
    HEq (segmentReversal (refinedSegmentLength k len)) (flatSegmentReversal n k len n' hsum w') :=
  heq_perm_of_val (flatSegment_length_eq n k len n' hsum w').symm _ _ fun _ => rfl

section Family

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The square-integrable representations `δ_{i,l}` of the refined segments `(i, l)`. -/
def refinedSegmentFamily
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier)) :
    letI := F.canonicalTopologicalData.topology
    ∀ q, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (refinedSegmentRank len n' q + 1) F.Carrier) :=
  fun q => δ (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2

/-- The permuted blocks of the refined segment list are the flattened blocks of `π'`. -/
theorem refinedSegment_blocks_heq
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier)) :
    HEq (permutedBlocks
        (B := segmentShape (refinedSegmentRank len n') (refinedSegmentLength k len))
        (refinedSegmentMove n k len n' hsum w')⁻¹
        (segmentBlocks F.canonicalTopologicalData (refinedSegmentLength k len)
          (refinedSegmentFamily len n' δ)))
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
        (permutedShape (segmentShape n k) w'⁻¹) (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => δ ((segmentShapePosition n k).symm (w' j)).1 l)) := by
  obtain ⟨hN, hB⟩ := refinedSegment_shape_heq n k len n' hsum w'
  refine heq_blocks_of_heq_shape _ hN hB (flatSegment_length_eq n k len n' hsum w').symm _ _
    fun y => ?_
  have key (κ κ' : SegmentKey k len) (h : κ = κ') : HEq (δ κ.1 κ.2.1) (δ κ'.1 κ'.2.1) := by
    subst h
    rfl
  exact (key _ _ (refinedSegmentKey_refinedSegmentMove n k len n' hsum w' y) :)

variable (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option maxHeartbeats 4000000 in
/-- MW §I.11, p. 642, the comparison of `N(w, y₁ρ, y₁λ)` with `N(wy₁, ρ, λ)` on the flattened list
`ρ` of `π'`: for the refined segment list, hypotheses (a) and (c) of
`SquareIntegrableSegmentDiagramStatement` follow from conditions (a) and (c) of §I.11, and
`squareIntegrableSegment_chainRangeLe` applies. -/
theorem flatSegment_chainRangeLe
    (hcoc : NormalizedCocycleStatement.{uF, uV})
    (htemp : TemperedHolomorphyStatement.{uF, uV})
    (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ i (l : Fin (len i)), SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n' i l + 1) F.Carrier))
    (hδ : ∀ i l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i l).representation ∧ IsUnitarizable (δ i l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i l).representation)
    (v : ∀ i, Fin (len i) → ℝ) (ε : ℝ) (hv : ∀ i l, |v i l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v i l|)
    (t : Fin m → ℂ)
    (ha : ∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ →
      -ε < (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₁ -
        permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t) j₂).re)
    (hc : ∀ i j : Fin m, i < j → -ε < (t i - t j).re) :
    ChainRangeLe ψ ν
      (B := (permutedShape (segmentShape n k) w'⁻¹).flatten
        (permutedSegmentRefinement n k len n' hsum w'))
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData
        (permutedShape (segmentShape n k) w'⁻¹) (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => δ ((segmentShapePosition n k).symm (w' j)).1 l))
      (refinedParameter _ (permutedSegmentRefinement n k len n' hsum w')
        (fun j l => v ((segmentShapePosition n k).symm (w' j)).1 l)
        (permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)))
      (flatSegmentArrangement n k len n' hsum w') (flatSegmentReversal n k len n' hsum w') := by
  obtain ⟨hN, hB⟩ := refinedSegment_shape_heq n k len n' hsum w'
  refine chainRangeLe_transport ψ ν hN hB (refinedSegment_blocks_heq n k len n' hsum w' δ)
    (refinedSegment_parameter_heq n k len n' hsum w' v t) (refinedSegmentMove_heq n k len n' hsum w')
    (refinedSegmentReversal_heq n k len n' hsum w') ?_
  refine squareIntegrableSegment_chainRangeLe ψ ν hcoc htemp hD (refinedSegmentRank len n')
    (refinedSegmentLength k len) (refinedSegmentFamily len n' δ)
    (fun q => hδ (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)
    (refinedSegmentMove n k len n' hsum w') (refinedSegmentShift len v t) ?_ ?_
  · intro j₁ j₂ hj
    rw [← refinedSegment_parameter_eq n k len n' hsum w' v t j₁,
      ← refinedSegment_parameter_eq n k len n' hsum w' v t j₂]
    exact refinedParameter_neg_one_lt _ _ ε (fun _ _ => hv _ _) _ ha _ _ hj
  · intro q q' hq
    have hv₁ := hv (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2
    have hv₂ := hv (finSigmaFinEquiv.symm q').1 (finSigmaFinEquiv.symm q').2
    have a₁ := abs_lt.mp hv₁.1
    have a₂ := abs_lt.mp hv₂.1
    have b₁ := neg_abs_le (v (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)
    have b₂ := le_abs_self (v (finSigmaFinEquiv.symm q').1 (finSigmaFinEquiv.symm q').2)
    unfold refinedSegmentShift
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rcases (finSigmaFinEquiv_symm_lt_iff q q').mp hq with h | ⟨h, _⟩
    · have h' := hc _ _ h
      simp only [Complex.sub_re] at h'
      linarith
    · have h' : (t (finSigmaFinEquiv.symm q).1).re = (t (finSigmaFinEquiv.symm q').1).re := by
        rw [h]
      linarith

end Family

end Langlands.NormalizedIntertwining
