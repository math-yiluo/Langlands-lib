import Langlands.Representation.Aubert.General.FaceSurjection
import Langlands.Representation.Aubert.General.RationalFaceComparison
import Langlands.Representation.Aubert.General.RationalOppositeCellUnit
import Langlands.Representation.Aubert.General.CanonicalRationalAssociatedLeviComparisonReductionProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof
import Langlands.Representation.Aubert.General.RationalLeviDecomposition

/-! # Inner Jacquet surjectivity on rational support categories -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
universe u v
open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme Group.RelativeWeylIndexing FaceStage StandardComplex CorrectedFiltration JacquetComplex CutComplex
open Langlands.AlgebraicGeometry.PointTopology

section
variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
/-- The ambient retained set of an intrinsic Levi parabolic. -/
def innerFaceIndex (J : Finset (SimpleRoot (iL) ν)) : Finset (SimpleRoot i ν) :=
  leviIndex K (J.map (faceLeviRootEquiv i ν hG hi hν K).toEmbedding)

variable (J : Finset (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν))
local notation "I₀" => innerFaceIndex hG i ν hi hν K J

theorem innerFaceIndex_card : (I₀).card = J.card := by
  rw [innerFaceIndex, card_leviIndex, card_map]

theorem innerFaceIndex_subset : I₀ ⊆ K := leviIndex_subset _ _

end

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)]

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
  rationalFaceLeviAffine rationalFaceLeviTopology

variable [Mono i.hom.hom.left] [Fintype (Weyl i)] (K : Finset (SimpleRoot i ν))
  [IsAffineHom (Standard.leviScheme i ν (rootSet i ν K)).X.hom]
  [Fintype (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  [LinearOrder (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν)]
  (n : Group.RelativeWeyl.normalizer (torusPoints i))
  (hn : QuotientGroup.mk n = longestRep (canonicalCoxeterSystem hG i hi ν hν) K)
  (ζ : cocharacterLattice T) (hζ : IsStandardCocharacter i ν (rootSet i ν K) ζ)

local notation "hL" => aubertLeviScheme_isConnectedReductive hG i ν hi hν K
local notation "iL" => Standard.leviTorusHom i ν (rootSet i ν K)
local notation "hiL" => leviAubertTorus_isMaximalSplitTorus hG i ν hi K
local notation "hνL" => leviAubertTorus_isGenericCocharacter hG i ν hi hν K

local notation "cs" => canonicalCoxeterSystem hG i hi ν hν
local notation "eK" => associatedFaceEmbedding hG i ν hi hν K
theorem associatedFace_image : univ.map eK = associatedSubset cs K := by
  have he : univ \ face eK ∅ = associatedSubset cs K := retained_rootEmbedding_empty _ _
  rwa [face_compl, sdiff_empty] at he

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)] [T2Space (RationalPoint k G.X)]

variable [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]

local notation "cmp" => rationalFaceComparison hG i ν hi hν K n hn ζ hζ
local notation "std" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "stdL" => isSemidirectDecomposition_of_standardCocharacterStatement
  (iL) ν standardCocharacter hL hiL hνL
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedUL" => canonicalStandardUnipotent_isClosed hL (iL) ν hiL hνL
local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν
local notation "closedQ" => rationalFaceComparison_closed hG i ν hi hν K n hn ζ hζ

variable (J : Finset (SimpleRoot (Standard.leviTorusHom i ν (rootSet i ν K)) ν))
local notation "I₀" => innerFaceIndex hG i ν hi hν K J

omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
  [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Mono i.hom.hom.left]
  [Fintype (Weyl i)] [Fintype (SimpleRoot (iL) ν)] [LinearOrder (SimpleRoot (iL) ν)]
  [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]
  [T2Space (RationalPoint k G.X)]
  [LocallyCompactSpace (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)]
  [NonarchimedeanGroup (RationalPoint k (Standard.leviScheme i ν (rootSet i ν K)).X)] in
/-- The two unipotent radicals giving restriction to the intrinsic parabolic
multiply to the ambient radical of its retained set. -/
theorem innerFaceIndex_product : IsProduct (unipotent i ν K) (leviRationalPointHomeomorph i ν K)
    1 (unipotent (iL) ν J) (unipotent i ν I₀) := by
  have hIK := innerFaceIndex_subset hG i ν hi hν K J
  refine isProduct_of_restriction (std K) (leviRationalPointHomeomorph i ν K) 1
    (P := parabolic i ν K) (U := unipotent i ν K) (fun x => by simp) (fun x => by simp)
    (antiU hIK) ((std I₀).unipotent_le.trans (monoP hIK)) ?_
  intro z
  simp only [inv_one, one_mul, mul_one, innerFaceIndex]
  exact (faceLevi_mem i ν hG hi hν K J z).2

local instance compactAmbient : ∀ s, CompactSpace (Induction.LeftQuotient
    ((rationalFaceFamily hG i ν hi hν).P s)) := rationalFaceFamily_compact hG i ν hi hν
local instance compactInner : ∀ s, CompactSpace (Induction.LeftQuotient
    ((rationalFaceFamily hL (iL) ν hiL hνL).P s)) := rationalFaceFamily_compact hL (iL) ν hiL hνL

/-- The signed comparison between the two rational terminal quotients in
inner degree `l`, in rational point coordinates of the Levi scheme. -/
def rationalFaceMap (l : ℕ) :=
  (cmp).cellMap.{u,u,max (u+1) v} (std K) (closedU K)
    (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) (closedQ) l

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "hN" => canonicalPointNormalizerComparison hG i hi
local notation "hZ" => canonicalPointCentralizerComparison hG i hi
local notation "hM" => canonicalStandardLevi_isClosed i ν
local notation "cm" => canonicalCoxeterMatrix hG i hi ν hν
local notation "hlen" => canonicalRootLengthComparison hG i hi ν hν
local notation "hpos" => canonicalPositiveSimpleReflectionComparison hG i hi ν hν
local notation "hIdent" => canonicalLeviWeylIdentification hG i hi ν hν

omit [Fintype (SimpleRoot i ν)] in
private theorem rationalFaceSections (I : Finset (SimpleRoot i ν)) (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I A)
    (m : Group.RelativeWeyl.normalizer (torusPoints i)) (hm : QuotientGroup.mk m = longestRep cs I) :
    letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
    let D := rationalFaceFamily hG i ν hi hν
    let s := associatedCoordinate cs I
    let X := (terminal.{u,u,max (u+1) v} D (Complex.terminalDegree I)).obj A
    ∀ a : X, ∃ F : (inductionJacquetFunctor.{u,max (u+1) v} (D.dec s.val) (D.closed s.val)).obj A,
      (∀ g : RationalPoint k G.X, termEval.{u,max (u+1) v} (D.dec s.val) (D.closed s.val) A F g ≠ 0 →
        ∃ p ∈ parabolic i ν (associatedSubset cs I), ∃ q ∈ parabolic i ν I,
          g = p * (m : RationalPoint k G.X)⁻¹ * q) ∧
      Jacquet.Localization.mk X.representation (unipotent i ν I) 1
        (SmoothRep.hom ((intoTerminal.{u,u,max (u+1) v} D s).app A) F) =
        Jacquet.Localization.mk X.representation (unipotent i ν I) 1 a := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let : DecidableEq (Weyl i) := Classical.decEq _
  intro D s X a
  have hgr := rationalAssociatedGradedExactnessStatement_of_targets.{u,v}
    rationalCorrectedGradedVanishing rationalCorrectedGradedTransitionStatement
  have hsurj := (hgr k G hG T i hi ν hν standardCocharacter standardParabolicOrder standardLeviIntersection
    roots hN hZ closedU hM limitU cm cs hlen hpos hIdent I A hA).1
  have hlift : (QuotientGroup.mk m : Weyl i) =
      (Support.rankOrderedElement (cs).length (associatedGrade cs I) (associatedGrade_lt cs I))⁻¹ := by
    rw [rankOrderedElement_associatedGrade, inv_inv, hm]
  have H := rationalCorrectedSurvivingSupport k G hG T i hi ν hν standardCocharacter
    standardParabolicOrder standardLeviIntersection roots hN hZ closedU hM limitU cm cs hlen hpos hIdent
    I (associatedCoordinate cs I).val (associatedGrade cs I) (associatedGrade_lt cs I) m hlift
  rw [rankOrderedElement_associatedGrade] at H
  exact exists_surviving_section.{u,u,max (u+1) v} (parabolic i ν) (levi i ν) (unipotent i ν)
    (std) (closedU) (standardUnipotent_isUnimodular i ν closedU limitU) (monoP) (antiU) A I
    (torusPoints i) cs (limitU I)
    (isBruhatCover_standard i ν rationalBruhat standardParabolicEndpoints standardParabolicOrder hG hi hν I)
    hsurj (m : RationalPoint k G.X) (H (isMinimal_associatedCoordinate cs I))
    (Jacquet.Localization.mk X.representation (unipotent i ν I) 1 a)

omit [Fintype (SimpleRoot i ν)] in
/-- At the degree of `J` the comparison is surjective after the Jacquet
functor at `J` if the original representation belongs to the corresponding
ambient support category. -/
theorem rationalFaceMap_surjective (A : aubertReps.{u,v} hG)
    (hA : rationalAubertSupport hG i ν hi hν I₀ A) :
    letI := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
    Function.Surjective (SmoothRep.hom
      (((cmp).innerCellMap.{u,u,max (u+1) v} (std K) (closedU K)
        (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) (closedQ)
        (stdL J) (closedUL J) (Fintype.card (SimpleRoot (iL) ν) - (I₀).card)).app A)) := by
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let : DecidableEq (Weyl i) := Classical.decEq _
  have hconj (x : RationalPoint k G.X) : x ∈ parabolic i ν (associatedSubset cs K) ↔
      (n : RationalPoint k G.X) * x * (n : RationalPoint k G.X)⁻¹ ∈ oppositeParabolic i ζ := by
    have hx := (associatedFace_empty hG i ν hi hν K n hn ζ hζ x).1
    rw [face_compl, sdiff_empty, associatedFace_image] at hx
    exact hx
  have hIK := innerFaceIndex_subset hG i ν hi hν K J
  have he := associatedFace_image hG i ν hi hν K
  have hcard := congrArg Finset.card he
  rw [card_map, card_univ, card_associatedSubset] at hcard
  have hd : Complex.terminalDegree I₀ = Fintype.card (SimpleRoot i ν) -
      Fintype.card (SimpleRoot (iL) ν) + (Fintype.card (SimpleRoot (iL) ν) - (I₀).card) := by
    unfold Complex.terminalDegree
    have := card_le_card hIK
    have := K.card_le_univ
    omega
  have ht : univ \ (associatedCoordinate cs I₀).val ⊆ univ.map eK := by
    rw [univ_sdiff_associatedCoordinate, he]
    exact associatedSubset_mono cs hIK
  have hresult := (cmp).innerCellMap_surjective_of_section.{u,u,max (u+1) v}
    (W := unipotent i ν I₀) (R := parabolic (iL) ν J) (L := levi (iL) ν J)
    (V := unipotent (iL) ν J) (std K) (closedU K)
    (rationalOppositeCellUnit.{u,v} hG i ν hi hν K ζ hζ) (closedQ) (stdL J) (closedUL J)
    (rationalOppositeCellUnit_range.{u,v} hG i ν hi hν K ζ hζ) A
    (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
      (iL) ν standardCocharacter hL hiL hνL J)
    (innerFaceIndex_product hG i ν hi hν K J)
    (Fintype.card (SimpleRoot (iL) ν) - (I₀).card) (Complex.terminalDegree I₀)
    hd (associatedCoordinate cs I₀) ht
  apply hresult
  intro a
  let m := nestedLongestLift (levi i ν) cs hIdent hIK n hn
  obtain ⟨F, hF, ha⟩ := rationalFaceSections.{u,v} hG i ν hi hν I₀ A hA m.val m.property.1 a
  refine ⟨F, ?_, ha⟩
  intro g hg
  exact nestedCell_subset cs (parabolic i ν) (monoP) hIK (std K)
    (opposite_isSemidirectDecomposition i ν standardCocharacter hG hi hν K ζ hζ).levi_le
    (n : RationalPoint k G.X) (m.val : RationalPoint k G.X) hconj m.property.2 (hF g hg)

end Langlands.Aubert.General.RationalPointFamily
