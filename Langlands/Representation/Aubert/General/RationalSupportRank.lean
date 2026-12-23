import Langlands.Representation.Aubert.General.RationalAubertOrthogonal
import Langlands.Representation.Smooth.FiniteLengthGrothendieckIso

/-! # Support, rank and the square on a cuspidal series -/

noncomputable section
set_option maxHeartbeats 1800000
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
local notation "modU" => standardUnipotent_isUnimodular i ν closedU
  (standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
    i ν standardCocharacter hG hi hν)
local notation "monoP" => standardParabolic_monotone i ν standardParabolicOrder hG hi hν
local notation "antiU" => standardUnipotent_antitone i ν standardParabolicOrder hG hi hν

local notation "limitU" => standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement
  i ν standardCocharacter hG hi hν

/-- Membership in the support category at `I` implies the rank condition at `I.card`. -/
theorem rationalAubertSupport_rank (I : Finset (aubertRoots hG i ν)) (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSupport hG i ν hi hν I X) : rationalAubertRank hG i ν hi hν I.card X := by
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
  intro π hπ hπX
  obtain ⟨K, hK'⟩ := rationalAubertSeries_exists hG i ν hi hν π hπ
  have hI := IsInSupportCategory.of_isSubquotient hX hπX
  have hK := rationalAubertSeries_support hG i ν hi hν K hK'
  refine ⟨K, (aubertAssociation_card hG i ν hi I K ?_).symm, hK'⟩
  exact exists_isAssociate_of_isInSupportCategory
    (rationalCuspidalSupportAssociation.{u,v} k G hG T i hi ν hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM)
    (fun _ _ _ hn hij σ hσ => isLeviCuspidal_conjugation i ν hG hi hν standardCocharacter
      standardLeviIntersection roots normCmp centCmp closedU closedM hn hij σ hσ)
    (fun _ _ _ hij => rootAssociation_inv i ν normCmp centCmp hij)
    (fun _ _ _ _ _ hik hkj => rootAssociation_mul i ν normCmp centCmp hik hkj) hπ hI hK

variable [LinearOrder (aubertRoots hG i ν)]

/-- At the matching rank, the terminal cokernel stays in the original support category. -/
theorem rationalAubertRankFunctor_support (I : Finset (aubertRoots hG i ν))
    (X : aubertReps.{u,v} hG) (hX : rationalAubertSupport hG i ν hi hν I X) :
    rationalAubertSupport hG i ν hi hν I
      ((rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj X) := by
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
  exact rationalSharpSupportRetention.{u,v} k G hG T i hi ν hν standardCocharacter
    standardParabolicOrder standardLeviIntersection roots normCmp centCmp closedU closedM limitU I X hX

/-- On the given support, the terminal cokernel at the matching rank has
finite length and the same rank whenever the input has finite length. -/
theorem rationalAubertRankFunctor_finite_rank (I : Finset (aubertRoots hG i ν))
    (X : aubertReps.{u,v} hG) (hX : rationalAubertSupport hG i ν hi hν I X) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let Y := (rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card).obj X
    X.HasFiniteLength → Y.HasFiniteLength ∧ rationalAubertRank hG i ν hi hν I.card Y := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro Y hx
  exact ⟨SmoothRep.hasFiniteLength_of_iso (rationalAubertIsoSharp hG i ν hi hν I hX)
    (rationalAubertFunctor_preservesFiniteLength.{u,v} hG i ν hi hν X hx),
    rationalAubertSupport_rank hG i ν hi hν I Y
      (rationalAubertRankFunctor_support hG i ν hi hν I X hX)⟩

/-- An objectwise involution on a representation in a cuspidal series. -/
def rationalAubertSquareIso (I : Finset (aubertRoots hG i ν)) (X : aubertReps.{u,v} hG)
    (hX : rationalAubertSeries hG i ν hi hν I X) :
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    D.obj (D.obj X) ≅ X := by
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
  intro D
  let F := rationalAubertRankFunctor.{u,v} hG i ν hi hν I.card
  have hs := rationalAubertSeries_support hG i ν hi hν I hX
  let e : D.obj X ≅ F.obj X := rationalAubertIsoSharp hG i ν hi hν I hs
  let e' : D.obj (F.obj X) ≅ F.obj (F.obj X) := rationalAubertIsoSharp hG i ν hi hν I
    (rationalAubertRankFunctor_support hG i ν hi hν I X hs)
  have hFF : Nonempty (F.obj (F.obj X) ≅ X) := by
    have eqF : F.obj = fun Y => StandardComplex.sharpObject.{u,u,max (u+1) v}
        (parabolic i ν) (levi i ν) (unipotent i ν) decP closedU modU monoP antiU Y I := rfl
    rw [eqF]
    exact rationalSharpInvolution.{u,v} k G hG T i hi ν hν standardCocharacter
      standardParabolicOrder standardLeviIntersection roots closedU closedM limitU I X hX
  exact D.mapIso e ≪≫ e' ≪≫ Classical.choice hFF

/-- On irreducibles the square of the connected Aubert functor is isomorphic to the input. -/
theorem rationalAubertSquare_of_irreducible (X : aubertReps.{u,v} hG) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    X.IsIrreducible → Nonempty (D.obj (D.obj X) ≅ X) := by
  intro D hX
  obtain ⟨I, hI⟩ := rationalAubertSeries_exists hG i ν hi hν X hX
  exact ⟨rationalAubertSquareIso hG i ν hi hν I X hI⟩

end Langlands.Aubert.General.RationalPointFamily
