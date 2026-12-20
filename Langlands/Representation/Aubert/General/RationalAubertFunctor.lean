import Langlands.Representation.Aubert.General.SupportAssembly
import Langlands.Representation.Aubert.General.CanonicalRationalComplex
import Langlands.Representation.Aubert.General.CanonicalRationalStructure
import Langlands.Representation.Aubert.General.RationalSupportCategoryDecompositionProof
import Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof

/-! # The covariant Aubert functor on connected reductive rational points -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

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

/-- Simple relative roots with affineness supplied by connected reductivity. -/
abbrev aubertRoots :=
  haveI := hG.isAffineHom
  SimpleRoot i ν

/-- Complex smooth representations for the evaluation topology on rational points. -/
abbrev aubertReps :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  SmoothRep.{0,u,max (u+1) v} ℂ (RationalPoint k G.X)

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

/-- The relation identifying associated standard Levi factors. -/
abbrev aubertAssociation : Setoid (Finset (aubertRoots hG i ν)) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  exact rootAssociationSetoid i ν normCmp centCmp

/-- The full support category `Alg({I})` at the standard Levi indexed by `I`. -/
abbrev rationalAubertSupport (I : Finset (aubertRoots hG i ν)) :
    ObjectProperty (aubertReps.{u,v} hG) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : T2Space k := BruhatTits.localField_t2Space k
  let : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k G.X) := Plancherel.rationalPoints_nonarchimedeanGroup G
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  exact supportProperty.{u,u,max (u+1) v} (parabolic i ν) (levi i ν) (unipotent i ν)
    decP closedU closedM decL (rootAssociation i ν normCmp centCmp) I

local notation "rel" => aubertAssociation hG i ν hi

theorem rationalAubertSupport_associated (I J : Finset (aubertRoots hG i ν))
    (e : (rel).r I J) (X : aubertReps.{u,v} hG) :
    rationalAubertSupport hG i ν hi hν I X → rationalAubertSupport hG i ν hi hν J X := by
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
  obtain ⟨n, hn⟩ := e
  exact rationalSupportCategoryAssociationInvariance.{u,v} k G hG T i hi ν hν
    standardCocharacter standardLeviIntersection roots normCmp centCmp closedU closedM I J n hn
    (rootAssociation_levi_membership i ν normCmp centCmp hG hi hν standardCocharacter hn) X

/-- The category of smooth representations decomposes by the classes of standard Levi factors. -/
theorem rationalAubertDecomposition :
    Renard.IsCategoryDecomposition (fun q : Quotient rel =>
      rationalAubertSupport.{u,v} hG i ν hi hν q.out) := by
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
  refine supportProperty_decomposition.{u,u,max (u+1) v} (parabolic i ν) (levi i ν)
    (unipotent i ν) decP closedU closedM decL (rootAssociation i ν normCmp centCmp) rel
    (rationalSupportCategoryDecomposition.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM)
    (rationalAubertSupport_associated.{u,v} hG i ν hi hν) ?_
  intro I J π hπ hI hJ
  exact exists_isAssociate_of_isInSupportCategory
    (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM)
    (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
    (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
    (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hπ hI hJ

variable [LinearOrder (aubertRoots hG i ν)]

/-- The covariant endofunctor obtained by applying the terminal quotient in the
support degree on each component of a smooth representation. -/
def rationalAubertFunctor : aubertReps.{u,v} hG ⥤ aubertReps.{u,v} hG := by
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
  exact StandardComplex.assembledSharp.{u,u,max (u+1) v} (parabolic i ν) (levi i ν)
    (unipotent i ν) decP closedU modU monoP antiU (rationalAubertSupport.{u,v} hG i ν hi hν)
    rel (rationalAubertDecomposition.{u,v} hG i ν hi hν)

instance rationalAubertFunctor_additive :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).Additive := by
  unfold rationalAubertFunctor
  infer_instance

instance rationalAubertFunctor_linear :
    (rationalAubertFunctor.{u,v} hG i ν hi hν).Linear ℂ := by
  unfold rationalAubertFunctor
  infer_instance

theorem rationalAubertFunctor_preservesFiniteLength :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.PreservesFiniteLength (rationalAubertFunctor.{u,v} hG i ν hi hν) := by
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
  exact StandardComplex.assembledSharp_preservesFiniteLength.{u,u,max (u+1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU
    (rationalAubertSupport.{u,v} hG i ν hi hν) rel (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (canonicalStandardParabolicFiniteLength.{u,v} hG i ν hi hν
      dynamicInductionFiniteLength dynamicJacquetFiniteLength)

/-- The connected Aubert action on the full finite-length category. -/
def rationalAubertAction :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  SmoothRep.finiteLengthAction (rationalAubertFunctor.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν)

instance rationalAubertAction_additive :
    (rationalAubertAction.{u,v} hG i ν hi hν).Additive := by
  unfold rationalAubertAction
  infer_instance

instance rationalAubertAction_linear :
    (rationalAubertAction.{u,v} hG i ν hi hν).Linear ℂ := by
  unfold rationalAubertAction
  infer_instance

end Langlands.Aubert.General.RationalPointFamily
