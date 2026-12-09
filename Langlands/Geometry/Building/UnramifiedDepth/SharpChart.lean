import Langlands.Geometry.Building.TameDescent.IntegerFieldBuildingComparison
import Langlands.Geometry.Building.KPRealDepthSubgroups

/-! # Root depth filtration under an isomorphism of valued fields -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building.KPApartmentData

section Transport

variable {k : Type u} [Field k]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left] {ω : kˣ → ℝ}
  (s : S ≅ T) (f : G ≅ H) (h : i ≫ f.hom = CommGroupScheme.groupHom s.hom ≫ j)
  (D : KPApartmentData i ω) (E : KPApartmentData j ω)

/-- In a based transport, the point map carries the root-generated depth subgroup onto
the corresponding subgroup at the transported apartment point. -/
theorem map_sharpFiltration_apartmentTransportAffineEquivOfMem
    (x₀ : D.Apartment) (h₀ : RootFunctionFamily.transportEquiv s f x₀.val ∈ E.carrier)
    (x : D.Apartment) (r : ℝ) :
    (D.sharpFiltration x (fun _ => r)).map (rationalPoints.map f.hom) =
      E.sharpFiltration (D.apartmentTransportAffineEquivOfMem s f h E x₀ h₀ x) (fun _ => r) := by
  let y := D.apartmentTransportAffineEquivOfMem s f h E x₀ h₀ x
  rw [D.sharpFiltration_eq_iSup, E.sharpFiltration_eq_iSup, Subgroup.map_iSup]
  refine (iSup_congr fun a : relativeRoots i => ?_).trans
    ((relativeRootsTransportEquiv s f h).surjective.iSup_comp
      (fun a : relativeRoots j => E.filtration y a.val r))
  apply SetLike.ext'
  change rationalPoints.map f.hom '' rootFiltration i x.val a.val r =
    rootFiltration j y.val (characterLattice.congr s a.val) r
  rw [apartmentTransportAffineEquivOfMem_val]
  exact image_rootFiltration_transport s f h x.val a.val r

end Transport

section FieldRestriction

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom]
  (i : S.toGrp ⟶ G) [Mono i.hom.hom.left]

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S
local notation "G_K" => baseChanged k K G
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i

private instance extendedAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance extendedMono : Mono (i_K).hom.hom.left := by
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  change Mono ((Over.pullback b).map i.hom.hom).left
  infer_instance

variable (hS : IsSplitTorus S.toGrp) (hE : RelativeRoot.HasOppositeFactorPairs i)
  (ω : Kˣ →* Multiplicative ℝ)
  (hω : ∃ t : kˣ, (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd ≠ 0)
  (hθ : Function.Bijective (rationalExtend k K G))

include hθ in
/-- For a field isomorphism, field restriction compares the root-generated
subgroups at every depth by the same rational point map as the chart. -/
theorem map_sharpFiltration_fieldExtendPoint
    (D : KPApartmentData (S := S_K) (G := G_K) (i_K) (fun t => (ω t).toAdd))
    (x : (fieldRestrict i hS hE ω hω D).Apartment) (r : ℝ) :
    ((fieldRestrict i hS hE ω hω D).sharpFiltration x (fun _ => r)).map
        (rationalExtend k K G) =
      D.sharpFiltration (fieldExtendPoint i hS hE ω hω D x) (fun _ => r) := by
  let y := fieldExtendPoint i hS hE ω hω D x
  have hPre : (fieldRestrict i hS hE ω hω D).sharpFiltration x (fun _ => r) =
      (D.sharpFiltration y (fun _ => r)).comap (rationalExtend k K G) := by
    rw [sharpFiltration_eq_iSup, sharpFiltration_eq_iSup, comap_iSup_of_bijective _ hθ]
    refine (iSup_congr fun a : relativeRoots i => ?_).trans
      ((rootsBaseChangeEquiv (K := K) G S hS i).surjective.iSup_comp
        (fun a : relativeRoots (T := S_K) i_K =>
          (D.filtration y a.val r).comap (rationalExtend k K G)))
    exact filtration_fieldExtendPoint i hS hE ω hω D x a.val a.property.1 r
  rw [hPre, Subgroup.map_comap_eq_self_of_surjective hθ.surjective]

end FieldRestriction

section EqualCharts

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω ω' : kˣ → ℝ}

theorem exists_isChartIso_of_eq_with_sharpFiltration {D E : KPApartmentData i ω} (h : D = E) :
    ∃ (a : D.Apartment ≃ᵃ[ℝ] E.Apartment) (Φ : D.ReducedBuilding ≃ E.ReducedBuilding),
      IsChartIso D E (MonoidHom.id _) 1 a Φ ∧ ∀ x (r : ℝ),
        D.sharpFiltration x (fun _ => r) = E.sharpFiltration (a x) (fun _ => r) := by
  subst E
  exact ⟨_, _, IsChartIso.refl D, fun _ _ => rfl⟩

theorem sharpFiltration_reindexOrder (D : KPApartmentData i ω) (h : ω = ω')
    (x : D.Apartment) (r : ℝ) :
    (D.reindexOrder h).sharpFiltration (D.reindexOrderApartment h x) (fun _ => r) =
      D.sharpFiltration x (fun _ => r) := by
  cases h
  rfl

end EqualCharts

end Langlands.Geometry.Building.KPApartmentData

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  (B : IntegerValuationBuildingData v G) (C : IntegerValuationBuildingData w H)

local notation "b" => algebraBaseMap k K
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i

/-- The based chart comparison for a valued-field isomorphism also identifies
the root-generated depth subgroups at the corresponding points. -/
theorem exists_basedChartIso_of_fieldIso_with_sharpFiltration
    (f : baseChanged k K G ≅ H) (s : S_K ≅ C.S)
    (hs : i_K ≫ f.hom = CommGroupScheme.groupHom s.hom ≫ C.i)
    (hbij : Function.Bijective (algebraMap k K))
    (horder : ∀ t : kˣ, IntegerValuation.order w
      (Units.map (algebraMap k K).toMonoidHom t) = IntegerValuation.order v t)
    (hν : ∃ t : kˣ, IntegerValuation.order v t ≠ 0)
    (hmax : IsMaximalSplitTorus (T := S_K) i_K) :
    ∃ (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (E : B.ReducedBuilding ≃ C.ReducedBuilding),
      B.apartment.IsChartIso C.apartment
        ((rationalPoints.map f.hom).comp (rationalExtend k K G)) 1 a E ∧
      ∀ x (r : ℝ), (B.apartment.sharpFiltration x (fun _ => r)).map
          ((rationalPoints.map f.hom).comp (rationalExtend k K G)) =
        C.apartment.sharpFiltration (a x) (fun _ => r) := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have : IsAffineHom (baseChanged k K G).X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom b)
    infer_instance
  have : Mono (i_K).hom.hom.left := mono_of_isMaximalSplitTorus hmax
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.1.1
  have hE : RelativeRoot.HasOppositeFactorPairs B.i := by
    have h := rootRankOneFactorization.{u} k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
    exact fun a ha x hx hx1 => (h a ha x hx hx1).1.exists
  let D := C.apartment.transport s.symm f.symm (torusTransport_inverse_square s f hs)
  let Z := B.centralizer.baseChangeOfBasedIso C.centralizer s f hs
  have hD : IntegerValuation.IsOmegaCompatible w D Z :=
    C.isOmegaCompatible.transport_basedIso w C.centralizer Z s.symm f.symm
      (torusTransport_inverse_square s f hs)
  let R := IntegerValuation.fieldRestrictApartment hS v w horder B.i hE hν D
  have hR : IntegerValuation.IsOmegaCompatible v R B.centralizer :=
    IntegerValuation.fieldRestrictApartment_isOmegaCompatible hS v w horder B.i hE hν D
      B.centralizer Z.bijective hD
  have hEq : R = B.apartment :=
    integerOmegaCompatibleApartmentUniqueness.{u} k v G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus B.centralizer R B.apartment hR B.isOmegaCompatible
  let ω : Kˣ →* Multiplicative ℝ :=
    (Int.castAddHom ℝ).toMultiplicative.comp (IntegerValuation.orderUnits w)
  have hω : ∃ t : kˣ, (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd ≠ 0 := by
    obtain ⟨t, ht⟩ := hν
    exact ⟨t, by change IntegerValuation.order w _ ≠ 0; rw [horder]; exact ht⟩
  have hω' : (fun t : kˣ => (ω (Units.map (algebraMap k K).toMonoidHom t)).toAdd) =
      IntegerValuation.order v := funext horder
  let P := KPApartmentData.fieldRestrict B.i hS hE ω hω D
  have hRP : R = P.reindexOrder hω' :=
    KPApartmentData.ext (by rw [KPApartmentData.reindexOrder_carrier]; rfl)
  obtain ⟨a₀, E₀, h₀, hsh₀⟩ := KPApartmentData.exists_isChartIso_of_eq_with_sharpFiltration
    (hEq.symm.trans hRP)
  obtain ⟨a₁, E₁, h₁, hsh₁⟩ := KPApartmentData.exists_isChartIso_of_eq_with_sharpFiltration
    (KPApartmentData.reindexOrder_symm P hω')
  have h₂ := KPApartmentData.isChartIso_reindexOrder (P.reindexOrder hω') hω'.symm
  have hθ := rationalExtend_bijective_of_bijective k K G hbij
  have h₃ := KPApartmentData.isChartIso_fieldRestrictBuildingEquiv B.i hS hE ω hω hθ
    (mem_normalizerPoints_rationalExtend_iff (K := K) B.i) D
  have hDC : D.transport s f hs = C.apartment :=
    KPApartmentData.transport_transport_symm s f hs C.apartment
  obtain ⟨z, hz⟩ := (D.transport_eq_iff_exists_mem s f hs C.apartment).1 hDC
  have h₄ := KPApartmentData.isChartIso_reducedBuildingTransportEquivOfMem
    s f hs D C.apartment z hz
  have hc := h₀.trans (h₂.trans (h₁.trans (h₃.trans h₄)))
  simp only [MonoidHom.comp_id, map_one, mul_one] at hc
  refine ⟨_, _, hc, ?_⟩
  intro x r
  let y := a₁ ((P.reindexOrder hω').reindexOrderApartment hω'.symm (a₀ x))
  let z' := KPApartmentData.fieldExtendPoint B.i hS hE ω hω D y
  change _ = C.apartment.sharpFiltration
    (D.apartmentTransportAffineEquivOfMem s f hs C.apartment z hz z') (fun _ => r)
  have hsh : B.apartment.sharpFiltration x (fun _ => r) =
      P.sharpFiltration y (fun _ => r) := by
    rw [hsh₀, show y = _ from rfl, ← hsh₁, KPApartmentData.sharpFiltration_reindexOrder]
  rw [hsh, ← Subgroup.map_map]
  rw [KPApartmentData.map_sharpFiltration_fieldExtendPoint B.i hS hE ω hω hθ D y r]
  exact KPApartmentData.map_sharpFiltration_apartmentTransportAffineEquivOfMem
    s f hs D C.apartment z hz z' r

end Langlands.Geometry.Building.IntegerValuationBuildingData
