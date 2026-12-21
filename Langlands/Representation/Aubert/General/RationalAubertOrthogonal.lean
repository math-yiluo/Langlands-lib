import Langlands.Representation.Aubert.General.RationalAubertRankAdjunction
import Langlands.Representation.Aubert.General.OrthogonalPairings
import Langlands.Representation.Aubert.General.RationalSharpInvolutionProof
import Langlands.Representation.Aubert.General.RationalSupportCategoryJacquetVanishingProof

/-! # Orthogonality between different support sizes -/

noncomputable section
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "decL" => isSemidirectDecomposition_in_levi i ν standardLeviIntersection hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

variable [LinearOrder (aubertRoots hG i ν)]

/-- The contragredient of the terminal quotient in degree `r - t`. -/
abbrev rationalAubertRankDual (t : ℕ) : (aubertReps.{u,v} hG)ᵒᵖ ⥤ aubertReps.{u,v} hG := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact (rationalAubertRankFunctor.{u,v} hG i ν hi hν t).op ⋙ SmoothRep.contragredientFunctor

/-- On a support of larger size, the terminal quotient at the smaller size vanishes. -/
theorem rationalAubertRankFunctor_vanish {I J : Finset (aubertRoots hG i ν)}
    (hlt : I.card < J.card) (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν J X) :
    Subsingleton ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj X) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  refine StandardComplex.sharp_subsingleton.{u,u,max (u+1) v} (parabolic i ν) (levi i ν)
    (unipotent i ν) decP closedU modU monoP antiU I X ?_
  intro K hK
  refine rationalSupportCategoryJacquetVanishing.{u,v} k G hG T i hi ν hν standardCocharacter
    standardLeviIntersection roots normCmp centCmp closedU closedM J K ?_ X hX
  intro L n hLK hJL _
  have hcard := rootAssociation_card_eq i ν normCmp centCmp hJL
  exact hlt.not_ge (hcard.trans_le ((Finset.card_le_card hLK).trans_eq hK))

/-- Pairings between unequal support sizes vanish after the corresponding terminal
quotient on the second argument. Only the first argument needs finite length. -/
theorem rationalAubertRankDual_orthogonal {I J : Finset (aubertRoots hG i ν)}
    (hne : I.card ≠ J.card) (X Y : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν I X)
    (hY : rationalAubertSupport hG i ν hi hν J Y)
    (hfin : haveI := hG.isAffineHom; letI : TopologicalSpace (RationalPoint k G.X) := pointTopology;
      X.HasFiniteLength) :
    Subsingleton (X ⟶ (rationalAubertRankDual.{u,v} hG i ν hi hν J.card).obj (Opposite.op Y)) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let F := rationalAubertRankFunctor.{u,v} hG i ν hi hν
  change PairingOrthogonal X ((F J.card).obj Y)
  rcases hne.lt_or_gt with hlt | hlt
  · have hFY : rationalAubertSupport hG i ν hi hν J ((F J.card).obj Y) :=
      rationalSharpSupportRetention.{u,v} k G hG T i hi ν hν standardCocharacter
        standardParabolicOrder standardLeviIntersection roots normCmp centCmp closedU closedM limitU J Y hY
    apply PairingOrthogonal.of_finiteLength hfin
    intro π hπ hπX
    obtain ⟨K, hK'⟩ := rationalAubertSeries_exists hG i ν hi hν π hπ
    have hI := IsInSupportCategory.of_isSubquotient hX hπX
    have hK := rationalAubertSeries_support hG i ν hi hν K hK'
    have he : I.card = K.card := by
      apply aubertAssociation_card hG i ν hi I K
      exact exists_isAssociate_of_isInSupportCategory
        (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
          standardLeviIntersection roots normCmp centCmp closedU closedM)
        (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
          standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
        (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
        (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hπ hI hK
    obtain ⟨e⟩ := rationalSharpInvolution.{u,v} k G hG T i hi ν hν standardCocharacter
      standardParabolicOrder standardLeviIntersection roots closedU closedM limitU K π hK'
    have eqF : (F K.card).obj = fun X => StandardComplex.sharpObject.{u,u,max (u+1) v}
        (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU X K := rfl
    have ee : (F K.card).obj ((F K.card).obj π) ≅ π := by
      rw [eqF]
      exact e
    apply PairingOrthogonal.of_iso ee
    exact (PairingOrthogonal.of_adjoint (X := (F J.card).obj Y) (F K.card)
      (rationalAubertRankAdjunction.{u,v} hG i ν hi hν K.card)
      (rationalAubertRankFunctor_vanish.{u,v} hG i ν hi hν (I := K) (J := J) (he.symm.trans_lt hlt) _ hFY)
      ((F K.card).obj π)).symm
  · exact PairingOrthogonal.of_adjoint (X := X) (F J.card)
      (rationalAubertRankAdjunction.{u,v} hG i ν hi hν J.card)
      (rationalAubertRankFunctor_vanish.{u,v} hG i ν hi hν (I := J) (J := I) hlt _ hX) Y

end Langlands.Aubert.General.RationalPointFamily
