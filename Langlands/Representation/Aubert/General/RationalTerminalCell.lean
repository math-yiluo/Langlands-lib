import Langlands.Representation.Aubert.Connected.StandardCell
import Langlands.Representation.Aubert.General.ConjugateTerms
import Langlands.Representation.Aubert.General.FaceTerminal
import Langlands.Group.RelativeWeylAssociatedSubsetEquiv

/-! # The open-cell map into the Jacquet module of a terminal quotient -/

noncomputable section
open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing FaceStage
open Langlands.AlgebraicGeometry.PointTopology

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

local notation "C" => rationalFaceFamily hG i ν hi hν
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν

/-- Inclusion into a terminal quotient, indexed by the retained subset. -/
def retainedIntoTerminal (K : Finset (SimpleRoot i ν)) (d : ℕ)
    (hd : Fintype.card (SimpleRoot i ν) - K.card = d) :
    inductionJacquetFunctor.{u,max (u+1) v} (std K) (closedU K) ⟶
      terminal.{u,u,max (u+1) v} C d := by
  have he : (fun J => inductionJacquetFunctor.{u,max (u+1) v} (std J) (closedU J)) K =
      inductionJacquetFunctor.{u,max (u+1) v} ((C).dec (univ \ K)) ((C).closed (univ \ K)) := by
    exact congrArg (fun J => inductionJacquetFunctor.{u,max (u+1) v} (std J) (closedU J))
      (show K = univ \ (univ \ K) by ext; simp)
  exact eqToHom he ≫ intoTerminal.{u,u,max (u+1) v} C
    (k := d) ⟨univ \ K, by rw [card_sdiff_of_subset (subset_univ K), card_univ, hd]⟩

variable [Mono i.hom.hom.left] [Fintype (Weyl i)]
  (K : Finset (SimpleRoot i ν)) (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)
  (d : ℕ) (hd : Fintype.card (SimpleRoot i ν) - K.card = d)

local notation "cs" => canonicalCoxeterSystem hG i hi ν hν
local notation "opp" => opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ
local notation "closedN" => isClosed_oppositeUnipotent_localField i ζ

/-- The opposite term projects through the standard summand at the associated
subset. The translation of the induced section is by `n` on the left. -/
def opposedIntoTerminal :
    inductionJacquetFunctor.{u,max (u+1) v} (opp) (closedN) ⟶
      terminal.{u,u,max (u+1) v} C d := by
  let J := associatedSubset cs K
  have hJ : J.card = K.card := card_associatedSubsetEquiv cs K
  have hm := associatedOpposite_mem_of_pointRootSigns i ν
    (canonicalPointNormalizerComparison hG i hi) (canonicalPointCentralizerComparison hG i hi)
    cs (canonicalRootLengthComparison hG i hi ν hν)
    (canonicalPositiveSimpleReflectionComparison hG i hi ν hν)
    (canonicalMinimalityLengthCriterion hG i hi ν hν) (canonicalAssociatedSubsetLaws hG i hi ν hν)
    hG hi hν (relativeRootSystem k G hG T i hi) standardCocharacter K n hn ζ hζ
  refine (inductionJacquetConjugationIso.{u,max (u+1) v} (opp) (std J) n.val⁻¹
    ?_ ?_ ?_ (closedN) (closedU J)).hom ≫
    retainedIntoTerminal.{u,v} hG i ν hi hν J d (by rw [hJ, hd])
  · intro x; rw [inv_inv]; exact (hm x).1
  · intro x; rw [inv_inv]; exact (hm x).2.1
  · intro x; rw [inv_inv]; exact (hm x).2.2

/-- The opposite open-cell unit followed by Jacquet restriction of the
opposite projection. This map is defined on all smooth objects. -/
def rationalTerminalCell : jacquetFunctor.{u,max (u+1) v} (opp) (closedN) ⟶
    terminal.{u,u,max (u+1) v} C d ⋙ jacquetFunctor.{u,max (u+1) v} (std K) (closedU K) :=
  Functor.whiskerLeft (jacquetFunctor.{u,max (u+1) v} (opp) (closedN))
    (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) ≫
    Functor.whiskerRight (opposedIntoTerminal.{u,v} hG i ν hi hν K n hn ζ hζ d hd)
      (jacquetFunctor.{u,max (u+1) v} (std K) (closedU K))

/-- An arrow from the standard term at `F X` to `X` has weight `w` when its
mate under the standard open-cell unit composes with the terminal cell to
`w` times the identity. Here `F` is the degree `d` terminal quotient. -/
def IsTerminalCellMate (X : aubertReps.{u,v} hG) (w : ℂ)
    (f : (inductionJacquetFunctor.{u,max (u+1) v} (std K) (closedU K)).obj
      ((terminal.{u,u,max (u+1) v} C d).obj X) ⟶ X) : Prop :=
  (rationalTerminalCell.{u,v} hG i ν hi hν K n hn ζ hζ d hd).app X ≫
    (Connected.rationalStandardCellUnit.{u,v} hG i ν hi hν K ζ hζ).app
      ((jacquetFunctor.{u,max (u+1) v} (std K) (closedU K)).obj ((terminal.{u,u,max (u+1) v} C d).obj X)) ≫
    (jacquetFunctor.{u,max (u+1) v} (opp) (closedN)).map f =
    w • 𝟙 ((jacquetFunctor.{u,max (u+1) v} (opp) (closedN)).obj X)

end Langlands.Aubert.General.RationalPointFamily
