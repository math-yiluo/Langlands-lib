import Langlands.Endoscopy.Weighted.DiagonalNodeTwists
import Langlands.Endoscopy.Weighted.DiagonalProductTrace
import Langlands.Endoscopy.Weighted.CellHitTotal

/-! # Induced diagonal coefficients for the trivial datum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial CentralProjection
open scoped ValuativeRel Classical
open InvariantCut InvariantFrame GMFamily

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
namespace RootInduction.DiagonalModel
open LocalData.LocalFactor
namespace FiniteLift
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)
  {F₀ E₀ : Type u} [Field F₀] [Field E₀]
  [Algebra (B.twist.P.deckFixed true) F₀] [IsFractionRing (B.twist.P.deckFixed true) F₀]
  [Algebra (B.twist.P.rationalPatch true) E₀] [IsFractionRing (B.twist.P.rationalPatch true) E₀]
  [Algebra F₀ E₀] [IsScalarTower (B.twist.P.deckFixed true) F₀ E₀] [Algebra B.k F₀]
  (U : B.FiniteLift F₀ E₀ x)
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)
variable (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized)
    (b : RegularParameter π ρ S) (N₀ : L.C.invariantCut.Interval)

local notation "H₀" => L.C.invariantCut.centers L.C.leviDirections hc he
local notation "Ws" => T.factors L hw hg hc he H R ht
local notation "Bs" => LocalData.Auxiliary.blocks (product he (Ws)) h hi
local notation "Is" => LocalData.PeelBlocks.family (Bs) b

section Coefficient
variable (P : Node S) (hr : (L.C.invariantCut.cuts E).Admits N₀ P) (d : ℕ) (a : ℂ)

local notation "I₀" => InducedBlockFamily.row (Is) N₀ P hr
local notation "Y₀" => nodeProducts he (Ws) b N₀ P hr h hi

/-- The total for the induced row, divided by the order of the degree kernel. -/
def nodeCoefficient (η : ambient ((I₀).datum.frame e) (I₀).datum.η) : ℂ :=
  faceTotal ((cellsProducts he (Ws) h hi b).induced N₀ P hr) (I₀).invariant ⊤ ∅ a
    (Nat.card B.k) (d * P.val.ncard) η / Nat.card (LinearMap.ker U.globalDegree)

/-- For the trivial coefficient character the class map can be chosen freely. -/
theorem nodeCoefficient_unit (i : (I₀).wholeBlock.block.C → LinearMap.ker U.globalDegree)
    (η : ambient ((I₀).datum.frame e) (I₀).datum.η) :
    U.nodeCoefficient L hw hg hc he H R T ht h hi b N₀ P hr d a η =
      (letI := U.globalDegree_finite_kernel
       faceHitTrace ((Y₀).withInvariant i) (I₀).invariant ⊤ ∅ a (Nat.card B.k)
         (d * P.val.ncard) η 0) := by
  let := U.globalDegree_finite_kernel
  exact (unitFaceTrace_total (I₀).invariant ⊤ ∅ a (Nat.card B.k)
    (d * P.val.ncard) η (Y₀) i).symm

/-- A class map supported on the endoscopic relations works for all central twists. -/
theorem nodeCoefficient_twist (i : (I₀).wholeBlock.block.C → LinearMap.ker U.globalDegree)
    (hs : ∀ u, i u ∈ U.fineRelations S) (z : U.NodeTwist)
    (η : ambient ((I₀).datum.frame e) (I₀).datum.η) :
    U.nodeCoefficient L hw hg hc he H R T ht h hi b N₀ P hr d a η =
      (letI := U.globalDegree_finite_kernel
       faceHitTrace ((Y₀).withInvariant i) (I₀).invariant ⊤ ∅ a (Nat.card B.k)
         (d * P.val.ncard) η (U.nodeCharacter z)) := by
  let := U.globalDegree_finite_kernel
  refine (U.nodeCoefficient_unit L hw hg hc he H R T ht h hi b N₀ P hr d a i η).trans ?_
  exact faceHitTrace_eq _ _ _ _ _ _ _ _ fun u => (U.nodeCharacter_eq z (hs u)).symm

end Coefficient

variable (d : ℕ) (a : ℂ) (ha : a ≠ 0) (f : Node S → ℂ)
local notation "Y" => U.sharedTraces (H₀) N₀ (Nat.card B.k) d f a ha

/-- Equality to the fine character sums in general position gives both trace identities
on the induced rows of the product. -/
theorem nodeTrace
    (hf : ∀ P (hp : (Y).Eligible P) (z : U.NodeTwist),
      let I := (Is).row N₀ P hp.1
      ∀ η, InGeneralPosition (I.datum.frame e)
        (I.directions.cut.fixedRow I.directions I.invariant ⊤) ⊤ η →
        U.nodeCoefficient L hw hg hc he H R T ht h hi b N₀ P hp.1 d a η =
          U.nodeTwistSum (H₀) N₀ (Nat.card B.k) d f a ha P hp z)
    {Place : Type*} (J₀ : PlacePartition Place) :
    let D₀ := U.nodeSums (H₀) N₀ (Nat.card B.k) d f a ha
    D₀.Ordinary (Nat.card B.k) d ((Is).values J₀ J₀.whole) ∧
      D₀.Decomposition (Nat.card B.k) d := by
  refine ⟨?_, U.nodeSums_decomposition (H₀) N₀ _ _ _ _ ha⟩
  apply (U.nodeSums_ordinary_iff (H₀) N₀ _ _ _ _ ha _).mpr
  intro P hp z
  rw [(Is).values_whole he J₀ hp.1]
  let := U.globalDegree_finite_kernel
  exact topTotal_count ((Is).row N₀ P hp.1).invariant a (Nat.card B.k) (d * P.val.ncard)
    (nodeProducts he (Ws) b N₀ P hp.1 h hi) ((integralProducts he (Ws) h hi b).induced N₀ P hp.1)
    ((measurableProducts h hi b he (Ws)).induced N₀ P hp.1) Nat.card_pos.ne' (hf P hp z)

end FiniteLift
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
