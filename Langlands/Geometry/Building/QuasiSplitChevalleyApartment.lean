import Langlands.Geometry.Building.GaloisChevalleyOrigin
import Langlands.Geometry.Building.IntegerOmegaApartmentUniqueness
import Langlands.Geometry.Building.IntegerValuationBuildingData
import Langlands.Geometry.Building.QuasiSplitIntegerApartmentExistenceProof
import Langlands.Geometry.Building.UnramifiedOmegaGaloisStable
import Langlands.GroupScheme.Rational.CentralizerCompatiblePinning

/-! # The unadjusted Chevalley point of a quasi-split apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

private instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

local notation "ω" => henselianSeparableAddValuation v hH K
local notation "order" => (fun x : Kˣ => Multiplicative.toAdd (henselianUnitsOrder v hH K x))

/-- The upper split apartment at the extended valuation of the henselian base. -/
abbrev henselianChevalleyApartment : KPApartmentData (S := T_K) j_K order :=
  P.chevalleyApartment P.pinning.chevalleyGroup ω order (henselianUnitsOrder_coe v hH K)
    (three_le_encard_range_henselianSeparableAddValuation v hH K hv)

/-- The split Chevalley origin at the extended valuation of the henselian base. -/
def henselianSplitChevalleyOrigin : (henselianChevalleyApartment hv hH P).Apartment :=
  P.chevalleyOrigin P.pinning.chevalleyGroup ω order (henselianUnitsOrder_coe v hH K)
    (three_le_encard_range_henselianSeparableAddValuation v hH K hv)

/-- The unrenormalized extension of the henselian valuation is invariant under coefficient
transport, so the upper Chevalley point is Galois fixed. -/
theorem galoisAction_henselianSplitChevalleyOrigin (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K P.torus G σ (henselianSplitChevalleyOrigin hv hH P).val =
      (henselianSplitChevalleyOrigin hv hH P).val :=
  P.galoisAction_chevalleyOrigin P.pinning.chevalleyGroup ω order
    (henselianUnitsOrder_coe v hH K) (three_le_encard_range_henselianSeparableAddValuation v hH K hv)
    (henselianSeparableAddValuation_invariant v hH K) σ

namespace IntegerValuationBuildingData

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P

set_option maxHeartbeats 800000 in
omit [FiniteDimensional k K] [IsGalois k K] in
private theorem splitOppositePairs : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
  have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
  exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists

/-- The unadjusted relative Chevalley root function family. It restricts the split pinning
origin by the centralizer torus inclusion and then by extension of rational points. -/
def chevalleyRootFunctionFamily : RootFunctionFamily B.S G := by
  letI : Smooth G.X.hom := B.isConnectedReductive.smooth
  exact torusFieldRestrictedRootFunctionFamily (T := T_K) (j := j_K)
    B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange (splitOppositePairs P)
    (o_K).isValuation s_K

theorem chevalleyRootFunctionFamily_mem (hjc : IsClosedSubgroup P.inclusion) :
    B.chevalleyRootFunctionFamily hv hH P hj ∈
    B.apartment.carrier := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  have hbij := Cartan.restrictionEvaluation_bijective_of_torusCentralizer
    B.isConnectedReductive B.isMaximalSplitTorus hjc hj hs
  let result := torusFieldRestrictedApartmentOfGaloisFixed B.i s P.inclusion
    quasiSplitMultipliableOpposite v hv hH B.isConnectedReductive B.isMaximalSplitTorus hs hjc hj
    P.isSplitTorus_baseChange P.isMaximalTorus_baseChange hbij (splitOppositePairs P)
    (henselianChevalleyApartment hv hH P) o_K (galoisAction_henselianSplitChevalleyOrigin hv hH P)
  have heq : result.1 = B.apartment :=
    (result.2.2.1.of_centralizerDatum v B.centralizer).eq_of_isMaximalSplitTorus
      B.isOmegaCompatible B.isConnectedReductive B.isMaximalSplitTorus
  exact heq ▸ result.2.2.2

variable (hjc : IsClosedSubgroup P.inclusion)

/-- The point of a compatible relative apartment defined by the descended Chevalley
valuation of the specified pinning of the actual centralizer. -/
def chevalleyPoint : B.Apartment :=
  ⟨B.chevalleyRootFunctionFamily hv hH P hj, B.chevalleyRootFunctionFamily_mem hv hH P hj hjc⟩

@[simp]
theorem chevalleyPoint_val : (B.chevalleyPoint hv hH P hj hjc).val =
    B.chevalleyRootFunctionFamily hv hH P hj := rfl

/-- Take the Chevalley point of a chosen compatible pinning retaining a specified
centralizer torus. The given finite Galois extension splits that torus. -/
def chevalleyPointOfCentralizer (C : TorusCentralizerTorusData B.i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj C.torus).toGrp) : B.Apartment := by
  letI : Smooth G.X.hom := B.isConnectedReductive.smooth
  letI : LocallyOfFiniteType G.X.hom := inferInstance
  let P := C.galoisCompatiblePinningData B.isMaximalSplitTorus.isSplitSubtorus.1
    B.isConnectedReductive rootDatumExistence hT
  exact B.chevalleyPoint hv hH P C.represents C.isClosedSubgroup

end IntegerValuationBuildingData

end Langlands.Geometry.Building
