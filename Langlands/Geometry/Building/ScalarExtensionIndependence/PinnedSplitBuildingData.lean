import Langlands.Geometry.Building.ScalarExtensionIndependence.TowerFactorization
import Langlands.Geometry.Building.ScalarExtensionIndependence.GaloisRestriction
import Langlands.Geometry.Building.ScalarExtensionIndependence.TorusRestrictionIdentity
import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.GroupScheme.Rational.InnerFormTrivialityBaseChange
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Rational.CentralizerCompatiblePinning
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # Building data over a splitting field on the base change of the pinned torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

omit [FiniteDimensional k K] [IsGalois k K] in
private theorem pinnedSplit_isMaximalSplitTorus :
    IsMaximalSplitTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion) :=
  P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange

omit [FiniteDimensional k K] [IsGalois k K] in
include hj in
private theorem pinnedSplit_isQuasiSplit :
    IsQuasiSplit ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) := by
  have hT : IsTorus P.torus.toGrp := IsTorus.of_baseChange
    (K := K) (T := P.torus.toGrp) P.isSplitTorus_baseChange.isTorus
  exact (IsSplitTorus.isQuasiSplit_of_torusCentralizer B.isMaximalSplitTorus.isSplitSubtorus.1
    B.isConnectedReductive B.i P.inclusion hj hT).fieldExtension

include hv hj in
private theorem exists_pinnedSplitCentralizer :
    letI := mono_of_isMaximalSplitTorus (pinnedSplit_isMaximalSplitTorus P)
    ∃ Z : CentralizerDatum (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus)
        ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion),
      IntegerValuation.IsOmegaCompatible (henselianExtensionValuation hv hH K)
        (normalizedSplitChevalleyApartment hv hH P) Z := by
  let := mono_of_isMaximalSplitTorus (pinnedSplit_isMaximalSplitTorus P)
  obtain ⟨D, Z, hDZ⟩ := quasiSplitIntegerApartmentExistence K (henselianExtensionValuation hv hH K)
    (henselianExtensionValuation_surjective hv hH K) (henselianExtensionValuation_henselian hv hH K)
    (baseChanged k K G) (pinnedSplit_isQuasiSplit P B hj) _ _ (pinnedSplit_isMaximalSplitTorus P)
  have hadd (x y : Kˣ) :
      IntegerValuation.order (henselianExtensionValuation hv hH K) (x * y) =
        IntegerValuation.order (henselianExtensionValuation hv hH K) x +
          IntegerValuation.order (henselianExtensionValuation hv hH K) y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hD : D = normalizedSplitChevalleyApartment hv hH P :=
    D.eq_of_isMaximalTorus_of_isSplitTorus P.pinning.isConnectedReductive
      P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hadd _
  exact ⟨Z, hD ▸ hDZ⟩

/-- Building data for `G ×ₖ K` over a finite Galois splitting field `K` of the torus of a
Galois-compatible pinning `P`: the maximal split torus is the base change of the torus of `P`,
and the apartment class is the normalized split apartment of `P`. -/
def pinnedSplitBuildingData :
    IntegerValuationBuildingData (henselianExtensionValuation hv hH K) (baseChanged k K G) :=
  letI := mono_of_isMaximalSplitTorus (pinnedSplit_isMaximalSplitTorus P)
  { isConnectedReductive := P.pinning.isConnectedReductive
    S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus
    i := (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion
    isMaximalSplitTorus := pinnedSplit_isMaximalSplitTorus P
    apartment := normalizedSplitChevalleyApartment hv hH P
    centralizer := Classical.choose (exists_pinnedSplitCentralizer hv hH P B hj)
    isOmegaCompatible := Classical.choose_spec (exists_pinnedSplitCentralizer hv hH P B hj) }

/-- The maximal split torus of `pinnedSplitBuildingData` is the base change of the torus of
`P`. -/
@[simp] theorem pinnedSplitBuildingData_S :
    (pinnedSplitBuildingData hv hH P B hj).S =
      (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus := rfl

/-- The inclusion of the maximal split torus of `pinnedSplitBuildingData` is the base change of
the inclusion of `P`. -/
@[simp] theorem pinnedSplitBuildingData_i :
    (pinnedSplitBuildingData hv hH P B hj).i =
      (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion := rfl

/-- The torus and inclusion of a Galois-compatible pinning whose torus represents the
centralizer of the maximal split torus, as torus data for that centralizer. -/
def pinningTorusData (hjc : IsClosedSubgroup P.inclusion) : TorusCentralizerTorusData B.i where
  torus := P.torus
  inclusion := P.inclusion
  isTorus := IsTorus.of_baseChange (K := K) (T := P.torus.toGrp) P.isSplitTorus_baseChange.isTorus
  isClosedSubgroup := hjc
  represents := hj

/-- The Galois-compatible pinning over another finite Galois splitting field `L` given by
`TorusCentralizerTorusData.galoisCompatiblePinningData` for the torus data of `P`. -/
def freshPinningData (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L]
    [LocallyOfFiniteType G.X.hom] (hjc : IsClosedSubgroup P.inclusion)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp) :
    GaloisCompatiblePinningData k L G :=
  (pinningTorusData P B hj hjc).galoisCompatiblePinningData (K := L)
    B.isMaximalSplitTorus.isSplitSubtorus.1 B.isConnectedReductive rootDatumExistence hT

/-- A Galois-compatible pinning over another finite Galois extension `L` splitting the torus
of `P`, whose torus and inclusion are literally those of `P`. -/
def freshPinning (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L]
    [LocallyOfFiniteType G.X.hom] (hjc : IsClosedSubgroup P.inclusion)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp) :
    GaloisCompatiblePinningData k L G where
  pinning := (freshPinningData P B hj L hjc hT).pinning
  torus := P.torus
  inclusion := P.inclusion
  torusIso := (freshPinningData P B hj L hjc hT).torusIso
  inclusion_eq := (freshPinningData P B hj L hjc hT).inclusion_eq
  action := (freshPinningData P B hj L hjc hT).action
  action_root := (freshPinningData P B hj L hjc hT).action_root
  rootVectors_compatible := (freshPinningData P B hj L hjc hT).rootVectors_compatible
  rootMaps := (freshPinningData P B hj L hjc hT).rootMaps
  rootMaps_compatible := (freshPinningData P B hj L hjc hT).rootMaps_compatible

omit [FiniteDimensional k K] [IsGalois k K] in
/-- The torus of `freshPinning` is the torus of `P`. -/
@[simp] theorem freshPinning_torus (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L]
    [LocallyOfFiniteType G.X.hom] (hjc : IsClosedSubgroup P.inclusion)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp) :
    (freshPinning P B hj L hjc hT).torus = P.torus := rfl

omit [FiniteDimensional k K] [IsGalois k K] in
/-- The inclusion of `freshPinning` is the inclusion of `P`. -/
@[simp] theorem freshPinning_inclusion (L : Type u) [Field L] [Algebra k L]
    [FiniteDimensional k L] [LocallyOfFiniteType G.X.hom] (hjc : IsClosedSubgroup P.inclusion)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp) :
    (freshPinning P B hj L hjc hT).inclusion = P.inclusion := rfl

end Langlands.Geometry.Building
