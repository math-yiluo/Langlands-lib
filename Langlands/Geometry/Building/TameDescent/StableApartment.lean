import Langlands.Geometry.Building.TorusInvariantConvex
import Langlands.Geometry.Building.TameDescent.ApartmentMetric
import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.SplitApartmentGaloisFixedPoint

/-! # A Galois-stable split torus and apartment comparison for descent -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.KPBuildingAssignment

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {𝔅 : KPBuildingAssignment.{u}}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {hG : IsConnectedReductive G}

section Comparison

variable {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {hH : IsConnectedReductive H}

local notation "B" => 𝔅.buildingData F G hG
local notation "C" => 𝔅.buildingData l H hH

private theorem map_apartment_of_torus (hB : 𝔅.IsAvailableFor F G hG)
    (hC : 𝔅.IsAvailableFor l H hH) (m : rationalPoints G) (h : rationalPoints H)
    (φ : 𝔅.building F G hG → 𝔅.building l H hH)
    (haff : ∀ g : rationalPoints G, ∃ (k : rationalPoints H) (a : (B).Apartment →ᵃ[ℝ] (C).Apartment),
      ∀ x, φ ((B).translatedApartmentMap g x) = (C).translatedApartmentMap k (a x))
    (htorus : ∀ s : rationalPoints (B).S.toGrp, ∃ t : rationalPoints (C).S.toGrp,
      ∀ y, φ ((m * rationalPoints.map (B).i s * m⁻¹) • y) =
        (h * rationalPoints.map (C).i t * h⁻¹) • φ y)
    (hne : ∃ y, φ y ∈ Set.range ((C).translatedApartmentMap h)) (x : (B).Apartment) :
    φ ((B).translatedApartmentMap m x) ∈ Set.range ((C).translatedApartmentMap h) := by
  let Y : Set (B).ReducedBuilding := {y | φ (m • y) ∈ Set.range ((C).translatedApartmentMap h)}
  refine (𝔅.datum F G hG).base.apartmentMap_mem_of_torus_invariant_convex Y ?_ ?_
    hB.affineRootSystem.apartmentAxioms hB.boundedSubgroups ?_ x
  · intro s y hy
    obtain ⟨t, ht⟩ := htorus s
    obtain ⟨a, ha⟩ := hy
    have hz := (C).centralizer_smul_apartmentMap (rationalPoints.map (C).centralizer.s t) a
    rw [← rationalPoints.map_comp_apply, (C).centralizer.comp_eq] at hz
    have he := ht (m • y)
    rw [mul_smul _ m⁻¹, inv_smul_smul, mul_smul m, ← ha,
      ValuationBuildingData.translatedApartmentMap, mul_smul _ h⁻¹, inv_smul_smul,
      mul_smul h, hz] at he
    exact ⟨_, he.symm⟩
  · intro g a b ha hb t ht
    change φ (m • g • (B).apartmentMap a) ∈ Set.range ((C).translatedApartmentMap h) at ha
    change φ (m • g • (B).apartmentMap b) ∈ Set.range ((C).translatedApartmentMap h) at hb
    change φ (m • g • (B).apartmentMap _) ∈ Set.range ((C).translatedApartmentMap h)
    obtain ⟨k, f, hf⟩ := haff (m * g)
    simp only [ValuationBuildingData.translatedApartmentMap, mul_smul] at hf
    rw [hf] at ha hb
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    rw [hf, AffineMap.apply_lineMap]
    obtain ⟨R, hR⟩ := hC.rootMetricRealization
    exact ⟨AffineMap.lineMap u v t,
      ValuationBuildingData.translatedApartmentMap_lineMap_eq R hR
        (g := h) (h := k) (z := f a) (w := f b) hu hv ht⟩
  · obtain ⟨y, hy⟩ := hne
    refine ⟨m⁻¹ • y, ?_⟩
    change φ (m • m⁻¹ • y) ∈ Set.range ((C).translatedApartmentMap h)
    rwa [smul_inv_smul]

end Comparison

section Stable

local notation "B" => 𝔅.buildingData F G hG

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

private theorem exists_fixed_in_chart {Γ : Type u} [Group Γ] [Finite Γ]
    (hB : 𝔅.IsAvailableFor F G hG) (h : rationalPoints G)
    (ρ : Γ →* Equiv.Perm (𝔅.building F G hG))
    (hρ : ∀ σ, ValuationBuildingData.IsBuildingIso B B (ρ σ))
    (hs : ∀ σ x, ρ σ ((B).translatedApartmentMap h x) ∈ Set.range ((B).translatedApartmentMap h)) :
    ∃ x, ∀ σ, ρ σ ((B).translatedApartmentMap h x) = (B).translatedApartmentMap h x := by
  have hN := hB.existenceOfBuilding.building.normalizerApartmentStabilizer
  have hinj : Function.Injective ((B).translatedApartmentMap h) := by
    obtain ⟨R, hR⟩ := hB.rootMetricRealization
    let := R.metric
    exact (hR h).injective
  have hact (σ : Γ) : ∃ a : (B).Apartment ≃ᵃ[ℝ] (B).Apartment,
      ∀ x, (B).translatedApartmentMap h (a x) = ρ σ ((B).translatedApartmentMap h x) := by
    obtain ⟨k, f, hf⟩ := (hρ σ).exists_affineEquiv h
    have he : Set.range ((B).translatedApartmentMap k) = Set.range ((B).translatedApartmentMap h) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        simpa only [hf, f.apply_symm_apply] using hs σ (f.symm x)
      · rintro ⟨x, rfl⟩
        obtain ⟨z, hz⟩ := hs σ⁻¹ x
        refine ⟨f z, ?_⟩
        rw [← hf, hz, map_inv]
        exact (ρ σ).apply_symm_apply _
    rw [ValuationBuildingData.range_translatedApartmentMap,
      ValuationBuildingData.range_translatedApartmentMap] at he
    have hn := ((B).smul_apartmentImage_eq_iff hN k h).mp he
    refine ⟨f.trans ((B).apartmentChartTransition k h hn), fun x => ?_⟩
    rw [AffineEquiv.trans_apply, ValuationBuildingData.translatedApartmentMap_transition, hf]
  choose a ha using hact
  let A : Γ →* ((B).Apartment ≃ᵃ[ℝ] (B).Apartment) :=
    { toFun := a
      map_one' := by
        ext x : 1
        apply hinj
        rw [ha, map_one]
        rfl
      map_mul' := by
        intro σ τ
        ext x : 1
        apply hinj
        change (B).translatedApartmentMap h (a (σ * τ) x) =
          (B).translatedApartmentMap h (a σ (a τ x))
        rw [ha, ha, ha, map_mul]
        rfl }
  obtain ⟨x, hx⟩ := exists_fixed_of_finite_affineAction A
  exact ⟨x, fun σ => (ha σ x).symm.trans (congrArg ((B).translatedApartmentMap h) (hx σ))⟩

end Stable

variable [Algebra F l] [FiniteDimensional F l] {e : ℕ}
  {ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)}
  {emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG}

local notation "B" => 𝔅.buildingData F G hG
local notation "C" => 𝔅.baseChangeBuildingData F l G hG

/-- If the rational points of a maximal split torus upstairs are Galois stable
and contain the extended points of a maximal split torus downstairs, the
corresponding apartments are compatible under the tame descent embedding. -/
theorem IsTameDescentEmbedding.maps_apartment_of_stable_torus
    (hemb : 𝔅.IsTameDescentEmbedding F l G hG e ρ emb) (hV : 𝔅.IsValid)
    (hρ : 𝔅.IsGaloisBuildingAction F l G hG ρ)
    (m : rationalPoints G) (h : rationalPoints (baseChanged F l G))
    (hstable : ∀ (σ : l ≃ₐ[F] l) (s : rationalPoints (C).S.toGrp),
      ∃ t, h * rationalPoints.map (C).i t * h⁻¹ =
        rationalConjugate F l G σ (h * rationalPoints.map (C).i s * h⁻¹))
    (hsub : ∀ s : rationalPoints (B).S.toGrp,
      ∃ t, h * rationalPoints.map (C).i t * h⁻¹ =
        rationalExtend F l G (m * rationalPoints.map (B).i s * m⁻¹))
    (x : (B).Apartment) :
    emb ((B).translatedApartmentMap m x) ∈ Set.range ((C).translatedApartmentMap h) := by
  have hC := hV l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)
  have hs (σ : l ≃ₐ[F] l) (z : (C).Apartment) :
      ρ σ ((C).translatedApartmentMap h z) ∈ Set.range ((C).translatedApartmentMap h) := by
    refine map_apartment_of_torus hC hC h h (ρ σ) ?_ ?_ ?_ z
    · intro g
      obtain ⟨k, a, ha⟩ := (hρ σ).1.exists_affineEquiv g
      exact ⟨k, a.toAffineMap, ha⟩
    · intro s
      obtain ⟨t, ht⟩ := hstable σ s
      exact ⟨t, fun y => by rw [(hρ σ).2, ht]⟩
    · exact ⟨(ρ σ).symm ((C).translatedApartmentMap h z), z, ((ρ σ).apply_symm_apply _).symm⟩
  obtain ⟨z, hz⟩ := exists_fixed_in_chart hC h ρ (fun σ => (hρ σ).1) hs
  obtain ⟨y, hy⟩ : (C).translatedApartmentMap h z ∈ Set.range emb := by
    rw [hemb.range_eq]
    exact hz
  refine map_apartment_of_torus (hV F G hG) hC m h emb ?_ ?_ ⟨y, z, hy.symm⟩ x
  · intro g
    obtain ⟨k, _, a, _, ha, _⟩ := hemb.apartments g
    exact ⟨k, a, ha⟩
  · intro s
    obtain ⟨t, ht⟩ := hsub s
    exact ⟨t, fun y => by rw [hemb.equivariant, ht]⟩

end Langlands.Geometry.Building.KPBuildingAssignment
