import Langlands.Representation.Aubert.General.RationalAubertExactStatement
import Langlands.Representation.Aubert.General.RationalCorrectedTheorem36Proof
import Langlands.Representation.Aubert.General.RationalSharpIrreducibleProof

/-! # Exactness and faithfulness of rational Aubert duality -/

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

local notation "roots" => relativeRootSystem k G hG T i hi
local notation "normCmp" => canonicalPointNormalizerComparison hG i hi
local notation "centCmp" => canonicalPointCentralizerComparison hG i hi
local notation "closedU" => canonicalStandardUnipotent_isClosed hG i ν hi hν
local notation "closedM" => canonicalStandardLevi_isClosed i ν
local notation "decP" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

local notation "rel" => aubertAssociation hG i ν hi
local notation "compactU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

variable [LinearOrder (aubertRoots hG i ν)]

theorem rationalAubertFunctor_preservesShortExact :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.PreservesFiniteLengthShortExact (rationalAubertFunctor.{u,v} hG i ν hi hν) := by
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
  exact StandardComplex.assembledSharp_preservesShortExact.{u,u,max (u+1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU
    (rationalAubertSupport.{u,v} hG i ν hi hν) rel (rationalAubertDecomposition.{u,v} hG i ν hi hν)
    (canonicalStandardParabolicFiniteLength.{u,v} hG i ν hi hν
      dynamicInductionFiniteLength dynamicJacquetFiniteLength)
    (fun I => rationalCorrectedTheorem36.{u,v} k G hG T i hi ν hν standardCocharacter
      standardParabolicOrder standardParabolicEndpoints standardLeviIntersection roots normCmp centCmp
      closedU closedM compactU I)

theorem rationalAubertFunctor_irreducible (X : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    X.IsIrreducible → ((rationalAubertFunctor.{u,v} hG i ν hi hν).obj X).IsIrreducible := by
  intro hX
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
  obtain ⟨I, hI⟩ := rationalAubertSeries_exists hG i ν hi hν X hX
  have hs := rationalAubertSeries_support hG i ν hi hν I hI
  exact SmoothRep.isIrreducible_of_iso (rationalAubertIsoSharp hG i ν hi hν I hs).symm
    (rationalSharpIrreducible.{u,v} k G hG T i hi ν hν standardCocharacter standardParabolicOrder
      standardLeviIntersection roots closedU closedM compactU I X hI)

theorem rationalAubertAction_exact :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.ExactOnFiniteLength (rationalAubertAction.{u,v} hG i ν hi hν) := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro X Y Z f g hfg
  exact SmoothRep.finiteLengthAction_exact
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_preservesShortExact.{u,v} hG i ν hi hν) f g hfg

instance rationalAubertAction_faithful : (rationalAubertAction.{u,v} hG i ν hi hν).Faithful := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  exact SmoothRep.PreservesFiniteLengthShortExact.faithful
    (rationalAubertFunctor_preservesShortExact.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν)
    (rationalAubertFunctor_irreducible.{u,v} hG i ν hi hν)

/-- The exact covariant Aubert functor, with the comparisons on ranks and supports. -/
theorem rationalAubertExact : RationalAubertExactStatement.{u,v} := by
  intro k _ _ _ _ G hG T i ν hi hν _
  exact ⟨rationalAubertAction_additive.{u,v} hG i ν hi hν,
    rationalAubertAction_linear.{u,v} hG i ν hi hν,
    rationalAubertAction_faithful.{u,v} hG i ν hi hν,
    rationalAubertAction_exact.{u,v} hG i ν hi hν,
    rationalAubertFunctor_preservesShortExact.{u,v} hG i ν hi hν,
    rationalAubertFunctor_irreducible.{u,v} hG i ν hi hν,
    fun t => ⟨rationalAubertRankIso.{u,v} hG i ν hi hν t⟩,
    fun I => ⟨rationalAubertSupportIso.{u,v} hG i ν hi hν I⟩⟩

end Langlands.Aubert.General.RationalPointFamily
