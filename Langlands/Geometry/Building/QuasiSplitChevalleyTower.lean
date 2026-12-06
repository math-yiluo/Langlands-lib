import Langlands.Geometry.Building.QuasiSplitFiniteSeparableExtension
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # The split Chevalley origin in a tower -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.SU3Root
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "jℓK" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ K))
  (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion)
local notation "T_K" => CategoryTheory.Functor.obj
  (CommGroupScheme.baseChange (algebraBaseMap k K)) P.torus
local notation "G_K" => baseChanged k K G
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "E" => normalizedSplitChevalleyApartment hvℓ hHℓ (Pℓ)

private instance iteratedTorusMono : Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left :=
    (Pℓ).isMaximalTorus_baseChange.2.1
  infer_instance

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional ℓ K] [IsGalois ℓ K] in
private theorem transported_origin_simple
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left]
    (b : (Pℓ).pinning.base.support) :
    ((D).apartmentTransportEquiv e f (towerBaseChangeIso_square k ℓ K P.inclusion)
      (normalizedSplitChevalleyOrigin hv hH P)).val
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
        ((Pℓ).rootMaps b).unitPoint = 0 := by
  have hχ : characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b) =
      characterLattice.congr e (characterLattice.congr P.torusIso (P.pinning.rootDatum.root b.1)) :=
    characterLattice.congr_trans P.torusIso e _
  have hg := (rfl : ((Pℓ).rootMaps b).unitPoint =
      @SplitPinning.NormalizedRootParametrization.unitPoint K _
        (baseChanged ℓ K (baseChanged k ℓ G))
        (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G))
        (@SplitPinning.mapGroupIso K _ (baseChanged k K G) (baseChanged ℓ K (baseChanged k ℓ G))
          (GaloisPinningData.baseChangeIsAffineHom K (G := G))
          (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G)) P.pinning f) b
        (@SplitPinning.NormalizedRootParametrization.mapGroupIso K _ (baseChanged k K G)
          (baseChanged ℓ K (baseChanged k ℓ G)) (GaloisPinningData.baseChangeIsAffineHom K (G := G))
          (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G))
          P.pinning f b (P.rootMaps b))).trans
    (@SplitPinning.NormalizedRootParametrization.mapGroupIso_unitPoint K _ (baseChanged k K G)
      (baseChanged ℓ K (baseChanged k ℓ G)) (GaloisPinningData.baseChangeIsAffineHom K (G := G))
      (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G)) P.pinning f b (P.rootMaps b))
  have hp : @SplitPinning.NormalizedRootParametrization.unitPoint K _ (baseChanged k K G)
      (GaloisPinningData.baseChangeIsAffineHom K (G := G)) P.pinning b (P.rootMaps b) =
        (P.rootMaps b).unitPoint := rfl
  let F := ((D).apartmentTransportEquiv e f (towerBaseChangeIso_square k ℓ K P.inclusion)
    (normalizedSplitChevalleyOrigin hv hH P)).val
  exact (congrArg₂ (fun χ g => F χ g) hχ hg).trans
    (((D).apartmentTransportEquiv_value e f (towerBaseChangeIso_square k ℓ K P.inclusion)
      (normalizedSplitChevalleyOrigin hv hH P) _ _).trans
      ((congrArg (fun g => (normalizedSplitChevalleyOrigin hv hH P).val
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root b.1)) g) hp).trans
        (normalizedSplitChevalleyOrigin_unitPoint hv hH P b)))

/-- The normalized origin of the restricted pinning is the transport of the normalized
origin of the original pinning along the tower isomorphisms. -/
theorem normalizedSplitChevalleyOrigin_tower_value
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus))
    (g : rationalPoints (baseChanged k K G)) :
    (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val
      (characterLattice.congr e χ) (rationalPoints.map (f).hom g) =
      (normalizedSplitChevalleyOrigin hv hH P).val χ g := by
  let x := (D).apartmentTransportEquiv e f (towerBaseChangeIso_square k ℓ K P.inclusion)
    (normalizedSplitChevalleyOrigin hv hH P)
  let A := (D).transport e f (towerBaseChangeIso_square k ℓ K P.inclusion)
  have horder : IntegerValuation.order (henselianExtensionValuation hv hH K) =
      IntegerValuation.order (henselianExtensionValuation hvℓ hHℓ K) :=
    congrArg IntegerValuation.order (henselianExtensionValuation_normalized_tower hv hH ℓ K).symm
  have hadd (r s : Kˣ) : IntegerValuation.order (henselianExtensionValuation hvℓ hHℓ K) (r * s) =
      IntegerValuation.order (henselianExtensionValuation hvℓ hHℓ K) r +
        IntegerValuation.order (henselianExtensionValuation hvℓ hHℓ K) s := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hA : A.reindexOrder horder = E := KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus
    (Pℓ).pinning.isConnectedReductive (Pℓ).isSplitTorus_baseChange
    (Pℓ).isMaximalTorus_baseChange hadd _ _
  have hx : x.val ∈ (E).carrier := by
    rw [← hA, KPApartmentData.reindexOrder_carrier]
    exact x.mem
  let y : (E).Apartment := ⟨x.val, hx⟩
  have hy : y = normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ) := by
    apply (E).eq_of_value_eq_of_span y _
      (Set.range fun b : (Pℓ).pinning.base.support =>
        characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
      (SplitPinning.mem_span_simpleRoots_of_torusIso (Pℓ).pinning (Pℓ).torusIso (Pℓ).inclusion_eq)
    rintro _ ⟨b, rfl⟩
    have hb := normalizedSplitChevalleyOrigin_unitPoint hvℓ hHℓ (Pℓ) b
    refine ⟨((Pℓ).rootMaps b).unitPoint, ?_, hb.trans_ne WithTop.zero_ne_top⟩
    exact (transported_origin_simple (ℓ := ℓ) hv hH P b).trans hb.symm
  rw [← hy]
  exact (D).apartmentTransportEquiv_value e f (towerBaseChangeIso_square k ℓ K P.inclusion)
    (normalizedSplitChevalleyOrigin hv hH P) χ g

/-- The extended Chevalley root values over the intermediate field are invariant under
transport from the direct base change, including automorphisms over the bottom field. -/
theorem henselianSplitChevalleyOrigin_tower_conjugate_value (τ : K ≃ₐ[k] K)
    (χ : characterLattice T_K) (g : rationalPoints G_K) :
    (henselianSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val
      (characterLattice.congr e (characterLattice.galoisRepresentation k K P.torus τ χ))
      (rationalPoints.map (f).hom (rationalConjugate k K G τ g)) =
    (henselianSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val
      (characterLattice.congr e χ) (rationalPoints.map (f).hom g) := by
  have hc : 0 < (henselianRamificationIndex hvℓ hHℓ K : ℝ) :=
    Nat.cast_pos.mpr (henselianRamificationIndex_spec hvℓ hHℓ K).1
  have hτ : (henselianSplitChevalleyOrigin hv hH P).val
      (characterLattice.galoisRepresentation k K P.torus τ χ) (rationalConjugate k K G τ g) =
        (henselianSplitChevalleyOrigin hv hH P).val χ g := by
    simpa only [galoisAction_henselianSplitChevalleyOrigin] using
      RootFunctionFamily.galoisAction_apply_conjugate k K P.torus G τ
        (henselianSplitChevalleyOrigin hv hH P).val χ g
  apply (scaleTop_strictMono hc).injective
  rw [← normalizedSplitChevalleyOrigin_scale, ← normalizedSplitChevalleyOrigin_scale,
    normalizedSplitChevalleyOrigin_tower_value, normalizedSplitChevalleyOrigin_tower_value,
    normalizedSplitChevalleyOrigin_scale, normalizedSplitChevalleyOrigin_scale, hτ]

local notation "toIterated" => rationalPoints.map (Iso.hom f)
local notation "o" => henselianSplitChevalleyOrigin hvℓ hHℓ (Pℓ)

set_option quotPrecheck false in
local notation "filtration" => rootFiltration jℓK (o).val

/-- The filtration in the iterated Chevalley apartment is preserved by simultaneous coefficient
transport on the direct base change, followed by the tower comparisons. -/
theorem henselianSplitChevalleyOrigin_tower_conjugate_mem_rootFiltration_iff
    (τ : K ≃ₐ[k] K) (χ : characterLattice T_K) (g : rationalPoints G_K) (r : ℝ) :
    toIterated (rationalConjugate k K G τ g) ∈
        filtration (characterLattice.congr e (characterLattice.galoisRepresentation k K P.torus τ χ)) r ↔
      toIterated g ∈ filtration (characterLattice.congr e χ) r := by
  rw [mem_rootFiltration, mem_rootFiltration,
    henselianSplitChevalleyOrigin_tower_conjugate_value hv hH P]
  refine and_congr ?_ Iff.rfl
  rw [rootGroupPoints_transport_iff e f (towerBaseChangeIso_square k ℓ K P.inclusion),
    rootGroupPoints_transport_iff e f (towerBaseChangeIso_square k ℓ K P.inclusion)]
  exact RelativeRoot.rationalConjugate_mem_subgroup_iff k K P.inclusion τ χ g

end Langlands.Geometry.Building
