import Langlands.BruhatTits.IntegralModels.ApartmentFacetBounds
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IncidentCocharacterFacet
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerBuildingFacetOrder
import Langlands.Geometry.Building.IntegerValuationAffineWeylProof
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Geometry.Building.TameDescent.ThetaFixedTorusApartment
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Reductive.TitsKernelIndexData

/-! # A fixed facet and a common apartment through a specified fixed point -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Filter
open scoped CategoryTheory.MonObj ValuativeRel Topology TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v H)

/-- Evaluating the negative cocharacter at an order-one element translates
the corresponding apartment by the positive reduced cocharacter direction. -/
theorem cocharacterPoint_smul_translatedApartmentMap (π : kˣ)
    (hπ : IntegerValuation.order v π = 1) (g : rationalPoints H)
    (ν : cocharacterLattice B.S) (a : B.Apartment) :
    rationalPoints.map (B.i ≫ (H.innerIso g).hom)
        (CocharacterUniformizer.cocharacterPoints k B.S (-ν) π) •
      (g • B.apartmentMap a) =
        g • B.apartmentMap (B.cocharacterDirection ν +ᵥ a) := by
  let s := CocharacterUniformizer.cocharacterPoints k B.S (-ν) π
  let z := B.cocharacterCentralizerPoint (-ν) π
  have hz : (B.centralizer.toNormalizer z : rationalPoints H) = rationalPoints.map B.i s := by
    change rationalPoints.map B.centralizer.j (rationalPoints.map B.centralizer.s s) = _
    rw [← rationalPoints.map_comp_apply, B.centralizer.comp_eq]
  have htrans : (B.translation z).toAdd = (1 : ℝ) ⊗ₜ[ℤ] ν := by
    show (B.translation (B.cocharacterCentralizerPoint (-ν) π)).toAdd = _
    rw [B.translation_cocharacterCentralizerPoint, hπ]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  rw [rationalPoints.map_comp_apply, rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul, ← hz, B.normalizer_smul_apartmentMap,
    B.isOmegaCompatible.smul_eq_vadd]
  change g • B.apartmentMap (Submodule.Quotient.mk (B.translation z).toAdd +ᵥ a) = _
  rw [htrans]
  rfl

/-- In a chart containing a split torus, its cocharacter evaluation acts
by the direction of the cocharacter pushed through the chart torus. -/
theorem cocharacterPoint_smul_translatedApartmentMap_of_factor
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (f : S ⟶ B.S)
    (π : kˣ) (hπ : IntegerValuation.order v π = 1) (g : rationalPoints H)
    (ν : cocharacterLattice S) (a : B.Apartment) :
    rationalPoints.map (CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom)
        (CocharacterUniformizer.cocharacterPoints k S (-ν) π) •
      (g • B.apartmentMap a) =
        g • B.apartmentMap (B.cocharacterDirection (ν ≫ f) +ᵥ a) := by
  have hneg : (-ν) ≫ f = -(ν ≫ f) := (cocharacterMapInt f).map_neg ν
  have hp : rationalPoints.map (CommGroupScheme.groupHom f)
      (CocharacterUniformizer.cocharacterPoints k S (-ν) π) =
      CocharacterUniformizer.cocharacterPoints k B.S (-(ν ≫ f)) π := by
    rw [← hneg]
    simp only [CocharacterUniformizer.cocharacterPoints, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, rationalPoints.map_apply, Category.assoc]
    rfl
  rw [rationalPoints.map_comp_apply, hp]
  exact B.cocharacterPoint_smul_translatedApartmentMap π hπ g (ν ≫ f) a

/-- Cocharacter directions transform by the actual torus automorphism induced
by the normalizer element. -/
theorem normalizer_smul_cocharacterStep (n : normalizerPoints B.i) (ε : ℝ)
    (ν : cocharacterLattice B.S) (a : B.Apartment) :
    n • (ε • B.cocharacterDirection ν +ᵥ a) =
      ε • B.cocharacterDirection (ν ≫ (normalizingAut B.i n).hom) +ᵥ (n • a) := by
  rw [KPApartmentData.smul_vadd, map_smul, cocharacterDirection, translationAction_mk]
  change ε • Submodule.Quotient.mk (normalizerAction B.i n ((1 : ℝ) ⊗ₜ[ℤ] ν)) +ᵥ (n • a) = _
  rw [normalizerAction_tmul]
  rfl

end IntegerValuationBuildingData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

local notation "K" => inertiaFixedField F

/-- A chart action preserves affine interpolation between two endpoints,
with the same parameter in any chart of the image segment. -/
theorem IsThetaBuildingAction.map_translatedApartmentMap_lineMap
    (hρ : IsThetaBuildingAction F θ B ρ) (t : Θ) (g g' : rationalPoints H)
    (a b a' b' : B.Apartment)
    (ha : ρ t (g • B.apartmentMap a) = g' • B.apartmentMap a')
    (hb : ρ t (g • B.apartmentMap b) = g' • B.apartmentMap b')
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ρ t (g • B.apartmentMap (AffineMap.lineMap a b ε)) =
      g' • B.apartmentMap (AffineMap.lineMap a' b' ε) := by
  obtain ⟨c, e, hc⟩ := hρ t
  let q := rationalPoints.map (θ t).asIso.hom g * c
  have hw (x x' : B.Apartment)
      (hx : ρ t (g • B.apartmentMap x) = g' • B.apartmentMap x') :
      (g'⁻¹ * q) • B.apartmentMap (e x) = B.apartmentMap x' := by
    rw [mul_smul]
    rw [show q • B.apartmentMap (e x) = ρ t (g • B.apartmentMap x) from
      (hc.map_smul_apartmentMap g x).symm, hx, inv_smul_smul]
  have h := B.apartment.smul_apartmentMap_lineMap_of_two_eq
    B.isConnectedReductive B.isMaximalSplitTorus (g'⁻¹ * q) (e a) (e b) a' b'
      (hw a a' ha) (hw b b' hb) hε₀ hε₁
  rw [hc.map_smul_apartmentMap, e.apply_lineMap]
  change q • B.apartmentMap (AffineMap.lineMap (e a) (e b) ε) = _
  simpa only [mul_smul, smul_inv_smul] using congrArg (g' • ·) h

variable {S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}

/-- A pointwise-fixed torus has fixed segments in its cocharacter directions
through any fixed point of a chart containing the torus. -/
theorem IsThetaBuildingAction.fixed_cocharacterStep
    (hρ : IsThetaBuildingAction F θ B ρ) (g : rationalPoints H) (f : S ⟶ B.S)
    (hf : ∀ t, (CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom) ≫
      (θ t).asIso.hom = CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom)
    {a : B.Apartment} (ha : ∀ t, ρ t (g • B.apartmentMap a) = g • B.apartmentMap a)
    (ν : cocharacterLattice S) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (t : Θ) :
    ρ t (g • B.apartmentMap (ε • B.cocharacterDirection (ν ≫ f) +ᵥ a)) =
      g • B.apartmentMap (ε • B.cocharacterDirection (ν ≫ f) +ᵥ a) := by
  obtain ⟨π, hπ⟩ := exists_order_eq_one F
  let s := CocharacterUniformizer.cocharacterPoints K S (-ν) π
  let i := CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom
  let b := B.cocharacterDirection (ν ≫ f) +ᵥ a
  have hb : rationalPoints.map i s • (g • B.apartmentMap a) = g • B.apartmentMap b :=
    B.cocharacterPoint_smul_translatedApartmentMap_of_factor f π hπ g ν a
  have hbfixed : ρ t (g • B.apartmentMap b) = g • B.apartmentMap b := by
    rw [← hb, hρ.map_smul, ha t, ← rationalPoints.map_comp_apply, hf t]
  have h := hρ.map_translatedApartmentMap_lineMap t g g a b a b (ha t) hbfixed hε₀ hε₁
  simpa only [b, AffineMap.lineMap_apply, vadd_vsub] using h

/-- A fixed subset in a common apartment through a specified fixed point,
with a fixed origin admitting small steps in every direction of the starting
torus. Its chart torus contains an actual conjugate of the starting torus. -/
structure FixedTorusFacetData (B : BuildingData F H) (ρ : Θ →* Equiv.Perm B.ReducedBuilding)
    (i : S.toGrp ⟶ H) (y : B.ReducedBuilding) where
  translate : rationalPoints H
  conjugator : rationalPoints H
  torusHom : S ⟶ B.S
  torus_comm : i ≫ (H.innerIso conjugator).hom =
    CommGroupScheme.groupHom torusHom ≫ B.i ≫ (H.innerIso translate).hom
  subset : Set B.Apartment
  origin : B.Apartment
  origin_mem : origin ∈ subset
  target : B.Apartment
  target_mem : target ∈ subset
  target_eq : translate • B.apartmentMap target = y
  bounded : ∀ f : B.Apartment →ᵃ[ℝ] ℝ, BddAbove (f '' subset)
  fixed : ∀ a ∈ subset, ∀ t : Θ, ρ t (translate • B.apartmentMap a) = translate • B.apartmentMap a
  cocharacter_step : ∀ ν : cocharacterLattice S, ∃ ε : ℝ,
    0 < ε ∧ ε ≤ 1 ∧ ε • B.cocharacterDirection (ν ≫ torusHom) +ᵥ origin ∈ subset

set_option maxHeartbeats 1500000 in
/-- Choose the fixed origin on a short generic cocharacter ray, then move its
facet into a common apartment with the specified fixed point. -/
theorem nonempty_fixedTorusFacetData [Finite Θ]
    (hρ : IsThetaBuildingAction F θ B ρ) (i : S.toGrp ⟶ H)
    (hi : IsSplitSubtorus i) (hθ : ∀ t, i ≫ (θ t).asIso.hom = i)
    (y : B.ReducedBuilding) (hy : ∀ t, ρ t y = y) :
    Nonempty (FixedTorusFacetData B ρ i y) := by
  obtain ⟨g, f, a, hf, ha⟩ := exists_thetaFixedPoint_translatedApartment_of_splitTorus B hρ i hi hθ
  have hfθ (t : Θ) : (CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom) ≫
      (θ t).asIso.hom = CommGroupScheme.groupHom f ≫ B.i ≫ (H.innerIso g).hom := by
    rw [hf, hθ t]
  let : Smooth H.X.hom := B.isConnectedReductive.smooth
  let chars : Set (characterLattice S) :=
    (fun χ : characterLattice B.S => f ≫ χ) '' relativeRoots B.i \ {0}
  have hchars : chars.Finite :=
    ((B.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots B.i).image _).sdiff
  obtain ⟨ν₀, hν₀⟩ := hi.1.exists_pairings_ne_zero chars hchars (fun _ h => h.2)
  have hregular (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ ∈ B.affineRoots)
      (hz : ψ.linear (B.cocharacterDirection (ν₀ ≫ f)) = 0)
      (ν : cocharacterLattice S) :
      ψ.linear (B.cocharacterDirection (ν ≫ f)) = 0 := by
    obtain ⟨α, hlin, _⟩ := B.apartment.affineRoots_subset_extendedAffineRoots hψ
    rw [hlin, B.rootForm_cocharacterDirection, ← latticePairing_precomp] at hz ⊢
    have hχ : f ≫ α.val = 0 := by
      by_contra hχ
      exact hν₀ _ ⟨⟨α, α.property, rfl⟩, hχ⟩ (by exact_mod_cast hz)
    simp only [hχ, map_zero, LinearMap.zero_apply, Int.cast_zero]
  have hΨ := B.isLocallyFiniteReflectionArrangement_of_hasOppositeFactorPairs B.hasOppositeFactorPairs
  have he := AffineRootSystem.GalleryGeometry.eventually_sign_smul_vadd hΨ a
    (B.cocharacterDirection (ν₀ ≫ f))
  obtain ⟨δ, hδ, hδI⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  let b := δ • B.cocharacterDirection (ν₀ ≫ f) +ᵥ a
  have hb (t : Θ) : ρ t (g • B.apartmentMap b) = g • B.apartmentMap b :=
    hρ.fixed_cocharacterStep g f hfθ ha ν₀ hδI.1.le hδI.2.le t
  have hkill (ψ : B.Apartment →ᵃ[ℝ] ℝ) (hψ : ψ ∈ B.affineRoots)
      (hψb : ψ b = 0) (ν : cocharacterLattice S) :
      ψ.linear (B.cocharacterDirection (ν ≫ f)) = 0 := by
    have hψa : ψ a = 0 := by
      by_contra hψa
      have heq := hδ ψ hψ hψa
      change SignType.sign (ψ b) = SignType.sign (ψ a) at heq
      rw [hψb, sign_zero, eq_comm, sign_eq_zero_iff] at heq
      exact hψa heq
    have hz : δ * ψ.linear (B.cocharacterDirection (ν₀ ≫ f)) = 0 := by
      simpa only [b, AffineRootSystem.GalleryGeometry.apply_smul_vadd, hψa, zero_add] using hψb
    exact hregular ψ hψ ((mul_eq_zero.mp hz).resolve_left hδI.1.ne') ν
  let Ξ : Set B.Apartment := {x | x ∈ AffineRootSystem.facet B.affineRoots b ∧
    ∀ t, ρ t (g • B.apartmentMap x) = g • B.apartmentMap x}
  have hstep (ν : cocharacterLattice S) :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε • B.cocharacterDirection (ν ≫ f) +ᵥ b ∈ Ξ := by
    have he := AffineRootSystem.GalleryGeometry.eventually_sign_smul_vadd hΨ b
      (B.cocharacterDirection (ν ≫ f))
    obtain ⟨ε, hε, hεI⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    refine ⟨ε, hεI.1, hεI.2.le, ?_, hρ.fixed_cocharacterStep g f hfθ hb ν hεI.1.le hεI.2.le⟩
    intro ψ hψ
    by_cases hψb : ψ b = 0
    · rw [hψb, AffineRootSystem.GalleryGeometry.apply_smul_vadd, hψb, hkill ψ hψ hψb ν,
        mul_zero, add_zero]
    · exact (hε ψ hψ hψb).symm
  obtain ⟨h, p, q, hp, hq⟩ := commonApartments F H B (g • B.apartmentMap b) y
  replace hp : h • B.apartmentMap p = g • B.apartmentMap b := hp
  replace hq : h • B.apartmentMap q = y := hq
  have heq : (h⁻¹ * g) • B.apartmentMap b = B.apartmentMap p := by
    rw [mul_smul, ← hp, inv_smul_smul]
  obtain ⟨n, hn, hnpatch⟩ := B.exists_normalizer_eq_on_translated_facetClosure (h⁻¹ * g) heq
  let Ω := (B.apartment.normalizerAffineEquiv n) '' Ξ ∪ {q}
  have hpatch (x : B.Apartment) (hx : x ∈ Ξ) :
      h • B.apartmentMap (B.apartment.normalizerAffineEquiv n x) = g • B.apartmentMap x := by
    have H := congrArg (h • ·) (hnpatch x (AffineRootSystem.facet_subset_facetClosure _ _ hx.1))
    simpa only [KPApartmentData.normalizerAffineEquiv_apply, mul_smul, smul_inv_smul] using H.symm
  let σ := normalizingAut B.i n
  refine ⟨{
    translate := h
    conjugator := h * (n : rationalPoints H) * g⁻¹
    torusHom := f ≫ σ.hom
    torus_comm := ?_
    subset := Ω
    origin := p
    origin_mem := Or.inl ⟨b, ⟨AffineRootSystem.mem_facet_self _ _, hb⟩, hn⟩
    target := q
    target_mem := Or.inr (Set.mem_singleton q)
    target_eq := hq
    bounded := ?_
    fixed := ?_
    cocharacter_step := ?_ }⟩
  · have hs : B.i ≫ (H.innerIso (n : rationalPoints H)).hom =
        CommGroupScheme.groupHom σ.hom ≫ B.i :=
      isNormalizingPoint_normalizingAut B.i n
    rw [← hf, innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc B.i, hs]
    simp only [Category.assoc]
    rfl
  · intro l
    change BddAbove (l '' ((B.apartment.normalizerAffineEquiv n) '' Ξ ∪ {q}))
    rw [Set.image_union, bddAbove_union, Set.image_singleton]
    refine ⟨?_, bddAbove_singleton⟩
    have hsys := B.isAffineRootSystemWithRankZero_affineRoots (exists_order_eq_one F)
    have hbdd := hsys.bddAbove_image_of_isFacet (AffineRootSystem.isFacet_facet B.affineRoots b)
      (l.comp (B.apartment.normalizerAffineEquiv n).toAffineMap)
    apply hbdd.mono
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  · intro x hx t
    rcases hx with ⟨z, hz, rfl⟩ | hq'
    · rw [hpatch z hz]
      exact hz.2 t
    · rw [Set.mem_singleton_iff.mp hq', hq]
      exact hy t
  · intro ν
    obtain ⟨ε, hε₀, hε₁, hε⟩ := hstep ν
    refine ⟨ε, hε₀, hε₁, Or.inl ⟨_, hε, ?_⟩⟩
    rw [KPApartmentData.normalizerAffineEquiv_apply, B.normalizer_smul_cocharacterStep, hn,
      Category.assoc]

end MaximalUnramified
end Langlands.Geometry.Building
