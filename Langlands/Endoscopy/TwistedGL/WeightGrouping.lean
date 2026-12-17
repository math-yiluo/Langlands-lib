import Langlands.Endoscopy.TwistedGL.LanglandsProjection
import Langlands.Endoscopy.TwistedGL.OrderedBlocks
import Langlands.Representation.Classification.TadicUnitaryStatement

/-! # Regrouping the centered strings by weight in one Levi block -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric NormalizedIntertwining Classification

universe uF uV

namespace Strings

variable {N : ℕ} {B : BlockShape N} (A : Strings B)

/-- The real exponents in the row indexed by `i`. -/
def rowWeights (i : Fin B.length) (a : Fin (A.rows i).length) : ℝ :=
  ((A.levels i a).val : ℝ) / 2

/-- Order the summands of the parameter before separating their weights. -/
def stringShape (i : Fin B.length) : BlockShape (B.size i) where
  length := A.count i
  size j := A.degree i j * A.dimension i j
  positive j := Nat.mul_pos (A.degree_pos i j) (A.dimension_pos i j)
  sum_eq := A.rank i

/-- Each summand contributes a string of equal-dimensional blocks. -/
def stringRefinement (i : Fin B.length) : BlockRefinement (A.stringShape i) :=
  fun j => BlockShape.uniform (A.degree i j) (A.dimension i j) (A.dimension_pos i j)

/-- The list in string order, with the weights decreasing within each string. -/
abbrev fine (i : Fin B.length) := (A.stringShape i).flatten (A.stringRefinement i)

/-- Recover the summand and position in its string. -/
def fineLabel (i : Fin B.length) : Fin (A.fine i).length ≃ A.Position i :=
  ((A.stringShape i).flattenBlockEquiv (A.stringRefinement i)).symm

/-- Filter the fine list to a single weight, retaining its string order. -/
def atLevel (i : Fin B.length) (a : Fin (A.rows i).length) : Finset (Fin (A.fine i).length) :=
  Finset.univ.filter fun k => A.weight i (A.fineLabel i k) = (A.levels i a).val

/-- The positions of the factors of the product at a fixed weight. -/
def levelIndex (i : Fin B.length) (a : Fin (A.rows i).length) :
    Fin (A.atLevel i a).card ≃ ↥(A.atLevel i a) :=
  ((A.atLevel i a).orderIsoOfFin rfl).toEquiv

/-- Subdivide each weight block into the contributing summands, reading them
in the order of the original strings. -/
def levelRefinement (i : Fin B.length) : BlockRefinement (A.rows i) := fun a =>
  { length := (A.atLevel i a).card
    size := fun k => A.dimension i (A.fineLabel i (A.levelIndex i a k).val).1
    positive := fun k => A.dimension_pos i _
    sum_eq := by
      refine ((A.levelIndex i a).sum_comp
        (fun k => A.dimension i (A.fineLabel i k.val).1)).trans ?_
      refine ((A.atLevel i a).sum_attach
        (fun k => A.dimension i (A.fineLabel i k).1)).trans ?_
      change _ = A.width i (A.levels i a).val
      rw [atLevel, width, Finset.sum_filter, Finset.sum_filter]
      exact Fintype.sum_equiv (A.fineLabel i) _ _ fun k => rfl }

/-- Exponents in the centered product for each summand. -/
def stringExponents (i : Fin B.length) (j : Fin (A.stringShape i).length)
    (k : Fin (A.stringRefinement i j).length) : ℝ :=
  ((A.degree i j : ℝ) - 1) / 2 - (k.val : ℝ)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

/-- A smooth representation on each summand before tensoring with the
Arthur `SL₂` representation. -/
abbrev Series :=
  letI := F.canonicalTopologicalData.topology
  ∀ i j, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A.dimension i j) F.Carrier)

variable (τ : A.Series.{uF, uV} F)

/-- Speh data with the actual rank and string length of each summand. -/
def spehDatum (i : Fin B.length) (j : Fin (A.count i)) :
    SpehDatum.{uF, uV} F F.canonicalTopologicalData where
  rank := A.dimension i j
  rank_pos := A.dimension_pos i j
  length := A.degree i j
  length_pos := A.degree_pos i j
  delta := τ i j

/-- The same representation occurs at each position of its string. -/
def repeatedSeries (i : Fin B.length) (j : Fin (A.stringShape i).length) :
    Blocks.{uF, max uF uV} F.canonicalTopologicalData (A.stringRefinement i j) :=
  fun _ => τ i j

/-- Untwisted GL factors at distinct weights, by normalized induction over
the summands at each weight. -/
def weightBlocks (i : Fin B.length) :
    Blocks.{uF, max uF uV} F.canonicalTopologicalData (A.rows i) :=
  letI := F.canonicalTopologicalData.topology
  fun a => (F.canonicalTopologicalData.normalizedProductInductionFunctor
    (A.levelRefinement i a)).obj
      (fun k => τ i (A.fineLabel i (A.levelIndex i a k).val).1)

end Strings

set_option maxHeartbeats 1500000 in
/-- In each original Levi block, induction of the products at distinct weights
is a globally sorted induction of the individual members of the strings. -/
def WeightGroupingStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {N : ℕ} {B : BlockShape N}
    (A : Strings B) (τ : A.Series.{uF, uV} F) (i : Fin B.length),
    letI := F.canonicalTopologicalData.topology
    let s := firstParameter (A.stringShape i) (A.stringRefinement i) (A.stringExponents i)
    let ρ := firstBlocks F (A.stringShape i) (A.stringRefinement i) (A.repeatedSeries F τ i)
    ∃ r : Equiv.Perm (Fin (A.fine i).length), Antitone (fun k => (s (r k)).re) ∧
      Nonempty (F.canonicalTopologicalData.twistedProductInduced (A.rows i)
        (A.weightBlocks F τ i) (A.rowWeights i) ≅
        induced F.canonicalTopologicalData (permutedShape (A.fine i) r⁻¹)
          (permutedBlocks r⁻¹ ρ) (permutedParameter r⁻¹ s))

end Langlands.Endoscopy.TwistedGL
