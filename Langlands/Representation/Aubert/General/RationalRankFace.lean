import Langlands.Representation.Aubert.General.RationalFaceSurjection
import Langlands.Representation.Aubert.General.RationalRankDetection
import Langlands.Representation.Aubert.General.RationalAubertOrthogonal

/-! # Signed comparison at fixed cuspidal rank -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
universe u v uI uG uV
open CategoryTheory AlgebraicGeometry Finset

namespace Langlands.Aubert.General.FaceStage
open Jacquet.Localization SmoothRep

open CutComplex
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

namespace Comparison
variable {C : Complex.ParabolicFamily ι B} {D : Complex.ParabolicFamily κ G} (E : Comparison C D)
  {P U : Subgroup G} (d : IsSemidirectDecomposition P E.M U) (hc : IsClosed (U : Set G))
  (η : 𝟭 (SmoothRep.{0,uG,max uI uG uV} ℂ E.M) ⟶
    normalizedInductionFunctor.{uG,max uI uG uV} E.dec E.closed ⋙ jacquetFunctor d hc)

variable [∀ s, CompactSpace (Induction.LeftQuotient (C.P s))]
  [∀ s, CompactSpace (Induction.LeftQuotient (D.P s))]
  [T2Space G] (hQ : IsClosed (E.Q : Set G))

variable {R L V : Subgroup B} (r : IsSemidirectDecomposition R L V) (hr : IsClosed (V : Set B))


/-- Use an explicitly given ambient degree for the cell comparison. -/
def cellMapDegree (k l : ℕ) (hl : Fintype.card κ - Fintype.card ι + k = l) :
    E.restrict.{uI,uG,uV} ⋙ terminal.{uI,uG,uV} C k ⟶
      terminal.{uI,uG,uV} D l ⋙ coarseJacquet d hc E.b :=
  hl ▸ E.cellMap.{uI,uG,uV} d hc η hQ k

theorem cellMapDegree_surjective (k l : ℕ) (hl : Fintype.card κ - Fintype.card ι + k = l)
    (A : SmoothRep.{0,uG,max uI uG uV} ℂ G)
    (j : ℕ) (hj : j = k)
    (hf : Function.Surjective (hom ((E.innerCellMap.{uI,uG,uV} d hc η hQ r hr j).app A))) :
    Function.Surjective (hom ((jacquetFunctor r hr).map
      ((E.cellMapDegree.{uI,uG,uV} d hc η hQ k l hl).app A))) := by
  subst l
  subst j
  exact hf

end Comparison

theorem innerJacquet_subsingleton
    {P M U : Subgroup G} (d : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set G))
    (b : B ≃ₜ* M) {R L V : Subgroup B} (e : IsSemidirectDecomposition R L V)
    (he : IsClosed (V : Set B)) {W : Subgroup G} (hV : IsLimitOfCompactSubgroups V)
    (hw : IsProduct U b 1 V W) (A : SmoothRep.{0,uG,uV} ℂ G)
    (hA : Subsingleton (Coinvariants A.representation W 1)) :
    Subsingleton ((jacquetFunctor.{uG,uV} e he).obj ((coarseJacquet d hc b).obj A)) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := doubleClass_surjective d hc b V A x
  obtain ⟨a', rfl⟩ := doubleClass_surjective d hc b V A y
  exact doubleClass_eq_of_mk_eq d hc b hV hw A (Subsingleton.elim _ _)

end Langlands.Aubert.General.FaceStage

namespace Langlands.Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

include hG hi hν in
private theorem rankFaceDegree [Fintype (SimpleRoot i ν)]
    [Fintype (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
    (t : ℕ) (ht : t ≤ K.card) :
    Fintype.card (SimpleRoot i ν) - Fintype.card (SimpleRoot (iL) ν) +
      (Fintype.card (SimpleRoot (iL) ν) - t) = Fintype.card (SimpleRoot i ν) - t := by
  have hc := congrArg Finset.card (associatedFace_image hG i ν hi hν K)
  rw [card_map, card_univ, card_associatedSubset] at hc
  have := K.card_le_univ
  omega

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] [T2Space (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "stdL" => isSemidirectDecomposition_of_standardCocharacterStatement
  (iL) ν standardCocharacter hL hiL hνL
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedUL" => canonicalStandardUnipotent_isClosed hL (iL) ν hiL hνL
local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

variable (J : Finset (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν))
local notation "I₀" => innerFaceIndex hG i ν hi hν K J
local notation "roots" => relativeRootSystem k G hG T i hi
local notation "hN" => canonicalPointNormalizerComparison hG i hi
local notation "hZ" => canonicalPointCentralizerComparison hG i hi
local notation "hM" => canonicalStandardLevi_isClosed i ν
local notation "rootsL" => relativeRootSystem k _ hL T (iL) hiL
local notation "bK" => leviRationalPointHomeomorph i ν K

omit [Fintype (Weyl i)] in
private theorem rankJacquet_vanish {I H : Finset (SimpleRoot i ν)} (hIH : I.card = H.card)
    (A : aubertReps.{u,v} hG) (hI : rationalAubertSupport hG i ν hi hν I A)
    (hH : ¬ rationalAubertSupport hG i ν hi hν H A) :
    Subsingleton ((jacquetFunctor.{u,max (u+1) v} (std H) (closedU H)).obj
      ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj A)) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  have hT : rationalAubertSupport hG i ν hi hν I ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj A) :=
    rationalSharpSupportRetention.{u,v} k G hG T i hi ν hν standardCocharacter
      standardParabolicOrder standardLeviIntersection roots hN hZ closedU hM limitU I A hI
  refine rationalSupportCategoryJacquetVanishing.{u,v} k G hG T i hi ν hν standardCocharacter
    standardLeviIntersection roots hN hZ closedU hM I H ?_ _ hT
  intro L m hLH hIL _
  have he := rootAssociation_card_eq i ν hN hZ hIL
  have h := eq_of_subset_of_card_le hLH (hIH.symm.trans he).le
  subst L
  exact hH (rationalAubertSupport_associated hG i ν hi hν I H ⟨m, hIL⟩ A hI)

attribute [local instance] compactAmbient compactInner
local notation "cmp" => rationalFaceComparison hG i ν hi hν K n hn ζ hζ
local notation "closedQ" => rationalFaceComparison_closed hG i ν hi hν K n hn ζ hζ

/-- The signed comparison at the two terminal degrees corresponding to rank `t`. -/
def rationalRankFaceMap (t : ℕ) (ht : t ≤ K.card) :
    coarseJacquet.{u,max (u+1) v}
      (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ)
      (isClosed_oppositeUnipotent_localField i ζ) bK ⋙
        rationalAubertRankFunctor.{u,v} hL (iL) ν hiL hνL t ⟶
    rationalAubertRankFunctor.{u,v} hG i ν hi hν t ⋙
      coarseJacquet.{u,max (u+1) v} (std K) (closedU K) bK := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  exact (cmp).cellMapDegree.{u,u,max (u+1) v} (std K) (closedU K)
    (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) (closedQ)
    (Fintype.card (SimpleRoot (iL) ν) - t) (Fintype.card (SimpleRoot i ν) - t)
    (rankFaceDegree hG i ν hi hν K t ht)

/-- Inner Jacquet test at any index of the given size. -/
theorem rationalRankFaceMap_inner (I : Finset (SimpleRoot i ν)) (hIJ : I.card = J.card)
    (ht : I.card ≤ K.card) (A : aubertReps.{u,v} hG)
    (hI : rationalAubertSupport hG i ν hi hν I A) :
    Function.Surjective (SmoothRep.hom
      ((jacquetFunctor.{u,max (u+1) v} (stdL J) (closedUL J)).map
        ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ I.card ht).app A))) := by
  let amb := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let := (hiL).isSplitSubtorus.mono
  let := simpleRelativeRootFintype (iL) rootsL (hiL).isSplitSubtorus.1 ν
  have he := (innerFaceIndex_card hG i ν hi hν K J).trans hIJ.symm
  by_cases hA : rationalAubertSupport hG i ν hi hν I₀ A
  · have htest := (cmp).cellMapDegree_surjective.{u,u,max (u+1) v} (std K) (closedU K)
      (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) (closedQ) (stdL J) (closedUL J)
      (Fintype.card (SimpleRoot (iL) ν) - I.card) (Fintype.card (SimpleRoot i ν) - I.card)
      (rankFaceDegree hG i ν hi hν K I.card ht) A
      (Fintype.card (SimpleRoot (iL) ν) - (I₀).card)
      (congrArg (Fintype.card (SimpleRoot (iL) ν) - ·) he)
    have hs := rationalFaceMap_surjective.{u,v} hG i ν hi hν K n hn ζ hζ J A hA
    apply htest
    dsimp +instances only [amb]
    exact hs
  · have hz := rankJacquet_vanish.{u,v} hG i ν hi hν he.symm A hI hA
    have hzero := innerJacquet_subsingleton.{u,max (u+1) v}
      (std K) (closedU K) bK (stdL J) (closedUL J)
      (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
        (iL) ν standardCocharacter hL hiL hνL J)
      (innerFaceIndex_product hG i ν hi hν K J)
      ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj A) hz
    intro x
    exact ⟨0, @Subsingleton.elim _ hzero _ x⟩

/-- Surjectivity on one support category when the target has the corresponding rank. -/
theorem rationalRankFaceMap_surjective (I : Finset (SimpleRoot i ν))
    (ht : I.card ≤ K.card) (A : aubertReps.{u,v} hG)
    (hI : rationalAubertSupport hG i ν hi hν I A)
    (hr : rationalAubertRank hL (iL) ν hiL hνL I.card
      ((coarseJacquet.{u,max (u+1) v} (std K) (closedU K) bK).obj
        ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj A))) :
    Function.Surjective (SmoothRep.hom
      ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ I.card ht).app A)) := by
  refine rationalAubertRank_surjective.{u,v} hL (iL) ν hiL hνL I.card
    ((rationalRankFaceMap.{u,v} hG i ν hi hν K n hn ζ hζ I.card ht).app A) hr ?_
  intro J hJ
  exact rationalRankFaceMap_inner.{u,v} hG i ν hi hν K n hn ζ hζ J I hJ.symm ht A hI

end Langlands.Aubert.General.RationalPointFamily
