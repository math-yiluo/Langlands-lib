import Langlands.Endoscopy.TwistedGL.WeightGrouping

/-!
# Regrouping the centered strings by weight

This module proves `WeightGroupingStatement`. In one block of the original Levi, the fine
indices of a level, read in increasing order, together with the decreasing order of the
levels, give a bijection from the consecutive list of the weight blocks to the fine list in
string order. Along this bijection the induction of the weight products, twisted by half
their doubled weights, is induction in stages of the individual factors at the same
exponents. See the paired Markdown.
-/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification

universe uF uV

namespace Strings

variable {N : ℕ} {B : BlockShape N} (A : Strings B) (i : Fin B.length)

/-- Membership in `atLevel` compares the doubled weight with the level. -/
theorem mem_atLevel {a : Fin (A.rows i).length} {k : Fin (A.fine i).length} :
    k ∈ A.atLevel i a ↔ A.weight i (A.fineLabel i k) = (A.levels i a).val := by
  simp [atLevel]

/-- The level of a fine index: the place of its doubled weight in the decreasing list
`levels`. -/
def fineLevel (k : Fin (A.fine i).length) : Fin (A.rows i).length :=
  (A.levels i).symm ⟨A.weight i (A.fineLabel i k), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The level of a fine index is its doubled weight. -/
theorem levels_fineLevel (k : Fin (A.fine i).length) :
    ((A.levels i (A.fineLevel i k)) : ℤ) = A.weight i (A.fineLabel i k) := by
  simp [fineLevel]

theorem mem_atLevel_fineLevel (k : Fin (A.fine i).length) :
    k ∈ A.atLevel i (A.fineLevel i k) :=
  (A.mem_atLevel i).mpr (A.levels_fineLevel i k).symm

/-- A fine index lies in exactly one level. -/
theorem fineLevel_eq_of_mem {a : Fin (A.rows i).length} {k : Fin (A.fine i).length}
    (h : k ∈ A.atLevel i a) : A.fineLevel i k = a := by
  apply (A.levels i).injective
  apply Subtype.ext
  rw [A.levels_fineLevel i k]
  exact (A.mem_atLevel i).mp h

/-- The levels are listed in decreasing order. -/
theorem levels_antitone :
    Antitone fun a : Fin (A.rows i).length => ((A.levels i a) : ℤ) := by
  intro a b hab
  change (((A.support i).orderIsoOfFin rfl (Fin.rev b)) : ℤ) ≤
    ((A.support i).orderIsoOfFin rfl (Fin.rev a))
  exact Subtype.coe_le_coe.mpr
    (((A.support i).orderIsoOfFin rfl).monotone (Fin.rev_le_rev.mpr hab))

/-- A level together with a position among the fine indices of that level is the same as
a fine index. -/
def levelPairEquiv :
    ((a : Fin (A.rows i).length) × Fin (A.levelRefinement i a).length) ≃
      Fin (A.fine i).length where
  toFun q := (A.levelIndex i q.1 q.2).val
  invFun k := ⟨A.fineLevel i k,
    (A.levelIndex i (A.fineLevel i k)).symm ⟨k, A.mem_atLevel_fineLevel i k⟩⟩
  left_inv := by
    rintro ⟨a, m⟩
    have key : ∀ (b : Fin (A.rows i).length) (_ : b = a)
        (hx : (A.levelIndex i a m).val ∈ A.atLevel i b),
        (⟨b, (A.levelIndex i b).symm ⟨_, hx⟩⟩ :
          (a : Fin (A.rows i).length) × Fin (A.levelRefinement i a).length) = ⟨a, m⟩ := by
      rintro b rfl hx
      exact congrArg (Sigma.mk b) ((A.levelIndex i b).symm_apply_apply m)
    exact key _ (A.fineLevel_eq_of_mem i (A.levelIndex i a m).property) _
  right_inv k := by simp

/-- The blocks of the weight blocks, listed consecutively, as fine indices. -/
def flatToFine :
    Fin ((A.rows i).flatten (A.levelRefinement i)).length ≃ Fin (A.fine i).length :=
  ((A.rows i).flattenBlockEquiv (A.levelRefinement i)).symm.trans (A.levelPairEquiv i)

/-- The weight blocks have as many factors in total as the strings have members. -/
theorem flatten_levelRefinement_length :
    ((A.rows i).flatten (A.levelRefinement i)).length = (A.fine i).length :=
  Fin.equiv_iff_eq.mp ⟨A.flatToFine i⟩

/-- The permutation sending a position of the list grouped by decreasing weight to the
corresponding position of the list in string order. -/
def weightOrder : Equiv.Perm (Fin (A.fine i).length) :=
  (finCongr (A.flatten_levelRefinement_length i).symm).trans (A.flatToFine i)

/-- `weightOrder` is `flatToFine` after the identification of the two index types. -/
theorem weightOrder_cast (q : Fin ((A.rows i).flatten (A.levelRefinement i)).length)
    (h : ((A.rows i).flatten (A.levelRefinement i)).length = (A.fine i).length) :
    A.weightOrder i (Fin.cast h q) = A.flatToFine i q :=
  rfl

/-- The level of the fine index at a position of the grouped list is its outer block. -/
theorem fineLevel_flatToFine (q : Fin ((A.rows i).flatten (A.levelRefinement i)).length) :
    A.fineLevel i (A.flatToFine i q) =
      (((A.rows i).flattenBlockEquiv (A.levelRefinement i)).symm q).1 :=
  A.fineLevel_eq_of_mem i (A.levelIndex i _ _).property

/-- The centered exponent of a fine index is half of the level containing it. -/
theorem firstParameter_eq_rowWeights (k : Fin (A.fine i).length) :
    firstParameter (A.stringShape i) (A.stringRefinement i) (A.stringExponents i) k =
      ((A.rowWeights i (A.fineLevel i k) : ℝ) : ℂ) := by
  have h := A.levels_fineLevel i k
  change (0 : ℂ) +
      ((A.stringExponents i (A.fineLabel i k).1 (A.fineLabel i k).2 : ℝ) : ℂ) =
    ((((A.levels i (A.fineLevel i k) : ℤ) : ℝ) / 2 : ℝ) : ℂ)
  rw [zero_add, h]
  congr 1
  simp only [stringExponents, weight]
  push_cast
  ring

/-- Read through `weightOrder`, the centered exponents decrease weakly. -/
theorem weightOrder_antitone :
    Antitone fun k => (firstParameter (A.stringShape i) (A.stringRefinement i)
      (A.stringExponents i) (A.weightOrder i k)).re := by
  intro k k' hkk'
  obtain ⟨q, rfl⟩ := (finCongr (A.flatten_levelRefinement_length i)).surjective k
  obtain ⟨q', rfl⟩ := (finCongr (A.flatten_levelRefinement_length i)).surjective k'
  simp only [finCongr_apply] at hkk' ⊢
  rw [A.weightOrder_cast, A.weightOrder_cast, A.firstParameter_eq_rowWeights,
    A.firstParameter_eq_rowWeights, Complex.ofReal_re, Complex.ofReal_re,
    A.fineLevel_flatToFine, A.fineLevel_flatToFine]
  have hq : q ≤ q' := (Fin.cast_le_cast _).mp hkk'
  have hout := (A.rows i).flattenOuter_mono (A.levelRefinement i) hq
  have hl := A.levels_antitone i hout
  have hl' : ((A.levels i (((A.rows i).flattenOuter (A.levelRefinement i)) q') : ℤ) : ℝ) ≤
      ((A.levels i (((A.rows i).flattenOuter (A.levelRefinement i)) q) : ℤ) : ℝ) := by
    exact_mod_cast hl
  simp only [rowWeights]
  change ((A.levels i (((A.rows i).flattenOuter (A.levelRefinement i)) q') : ℤ) : ℝ) / 2 ≤
    ((A.levels i (((A.rows i).flattenOuter (A.levelRefinement i)) q) : ℤ) : ℝ) / 2
  linarith

/-- The consecutive list of the weight blocks is the fine list read through `weightOrder`. -/
theorem weightOrder_shape_eq :
    (A.rows i).flatten (A.levelRefinement i) =
      permutedShape (A.fine i) (A.weightOrder i)⁻¹ := by
  refine BlockShape.ext_of_size (A.flatten_levelRefinement_length i) fun q => ?_
  change _ = (A.fine i).size ((A.weightOrder i)⁻¹⁻¹ (Fin.cast _ q))
  rw [inv_inv, A.weightOrder_cast]
  rfl

/-- The outer exponents of the weight blocks, with inner exponents zero, are the centered
exponents read through `weightOrder`. -/
theorem weightOrder_params_heq :
    HEq (fun q : Fin ((A.rows i).flatten (A.levelRefinement i)).length =>
        ((A.rowWeights i (((A.rows i).flattenBlockEquiv (A.levelRefinement i)).symm q).1 : ℝ) :
          ℂ) + ((0 : ℝ) : ℂ))
      (permutedParameter (A.weightOrder i)⁻¹
        (firstParameter (A.stringShape i) (A.stringRefinement i) (A.stringExponents i))) := by
  refine params_heq_of_cast (A.weightOrder_shape_eq i) _ _ fun q => ?_
  have h := A.firstParameter_eq_rowWeights i (A.flatToFine i q)
  rw [A.fineLevel_flatToFine] at h
  rw [Complex.ofReal_zero, add_zero]
  exact h.symm

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- The twist by `ν⁰` is the identity. -/
def zeroExponentIso {r : ℕ}
    (X : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) :
    F.canonicalTopologicalData.segmentFactor X 0 ≅ X := by
  letI := F.canonicalTopologicalData.topology
  refine SmoothRep.mkIso (equivOfRepresentationEq ?_)
  change Langlands.twist (realPowerCharacter (F.canonicalTopologicalData.determinantNorm r) 0)
    X.representation = X.representation
  rw [realPowerCharacter_zero, Langlands.Clifford.twist_one]

variable (τ : A.Series.{uF, uV} F)

/-- The factors of the weight block `a`, read in string order. -/
abbrev levelSeries (a : Fin (A.rows i).length) :
    Blocks.{uF, max uF uV} F.canonicalTopologicalData (A.levelRefinement i a) :=
  fun k => τ i (A.fineLabel i (A.levelIndex i a k).val).1

/-- Each weight block is the product of its factors with all real exponents zero. -/
def weightBlockIso (a : Fin (A.rows i).length) :
    A.weightBlocks F τ i a ≅ F.canonicalTopologicalData.twistedProductInduced
      (A.levelRefinement i a) (A.levelSeries i F τ a) (fun _ => 0) :=
  letI := F.canonicalTopologicalData.topology
  (F.canonicalTopologicalData.normalizedProductInductionFunctor (A.levelRefinement i a)).mapIso
    (Pi.isoMk fun k => (zeroExponentIso F (A.levelSeries i F τ a k)).symm)

/-- The factors of the weight blocks are the repeated factors of the strings read through
`weightOrder`. -/
theorem weightOrder_blocks_heq :
    HEq (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData (A.rows i)
        (A.levelRefinement i) (A.levelSeries i F τ))
      (permutedBlocks (A.weightOrder i)⁻¹
        (firstBlocks F (A.stringShape i) (A.stringRefinement i) (A.repeatedSeries F τ i))) := by
  refine blocks_heq_of_cast F.canonicalTopologicalData (A.weightOrder_shape_eq i) _ _
    fun q => ?_
  have key : ∀ x y : Fin (A.fine i).length, x = y →
      HEq (τ i (A.fineLabel i x).1) (τ i (A.fineLabel i y).1) := by
    rintro x _ rfl
    rfl
  let ij := ((A.rows i).flattenBlockEquiv (A.levelRefinement i)).symm q
  exact key (A.levelIndex i ij.1 ij.2).val
    ((A.weightOrder i)⁻¹⁻¹ (Fin.cast (A.flatten_levelRefinement_length i) q)) rfl

end Strings

set_option maxHeartbeats 1500000 in
/-- In each original Levi block, induction of the products at distinct weights is the
induction of the individual members of the strings in an order of weakly decreasing
exponents. -/
theorem weightGrouping : WeightGroupingStatement.{uF, uV} := by
  intro p _ F N B A τ i s ρ
  let := F.canonicalTopologicalData.topology
  refine ⟨A.weightOrder i, A.weightOrder_antitone i, ⟨SmoothRep.mkIso ?_⟩⟩
  exact ((yEquiv F.canonicalTopologicalData (A.rows i) (A.weightBlocks F τ i)
      (A.rowWeights i)).trans
    (refinementSourceEquiv F.canonicalTopologicalData (A.rows i) (A.levelRefinement i)
      (A.weightBlocks F τ i) (A.levelSeries i F τ) (fun _ _ => 0)
      (fun a => (A.rowWeights i a : ℂ)) (A.weightBlockIso i F τ))).trans
    (inducedCast F.canonicalTopologicalData (A.weightOrder_shape_eq i)
      (A.weightOrder_blocks_heq i F τ) (A.weightOrder_params_heq i))

end Langlands.Endoscopy.TwistedGL
