import Langlands.Geometry.Building.TameDescent.ApartmentMetric
import Langlands.Geometry.Building.ApartmentFacetClosureFixing
import Langlands.Geometry.Building.ApartmentFixedPointReduction
import Langlands.Geometry.Building.GenericVertexApartmentRigidity

/-! # Rigidity of semilinear maps of buildings that are affine on the base apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace ValuationBuildingData

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom]
  {B₁ : ValuationBuildingData H} {B₂ : ValuationBuildingData G}

/-- A factorization of the restriction of `M` to the translated chart `g · A(S)` through one
target chart and an affine map. -/
structure ApartmentMapFactorization (B₁ : ValuationBuildingData H) (B₂ : ValuationBuildingData G)
    (M : B₁.ReducedBuilding → B₂.ReducedBuilding) (g : rationalPoints H) where
  /-- The rational point translating the base chart of the target. -/
  target : rationalPoints G
  /-- The affine comparison in the specified charts. -/
  affineMap : B₁.Apartment →ᵃ[ℝ] B₂.Apartment
  /-- The affine comparison represents `M` in these charts. -/
  commutes : ∀ x, M (B₁.translatedApartmentMap g x) =
    B₂.translatedApartmentMap target (affineMap x)

variable {P : Type u} [Field P] [ValuativeRel P] [TopologicalSpace P]
  [IsNonarchimedeanLocalField P] {J : GroupScheme (Spec (CommRingCat.of P))} [IsAffineHom J.X.hom]
  {B₃ : ValuationBuildingData J}

/-- Compose two affine factorizations with a common intermediate chart. -/
def ApartmentMapFactorization.comp
    {M : B₁.ReducedBuilding → B₂.ReducedBuilding} {N : B₂.ReducedBuilding → B₃.ReducedBuilding}
    {g : rationalPoints H} (a : B₁.ApartmentMapFactorization B₂ M g)
    (b : B₂.ApartmentMapFactorization B₃ N a.target) :
    B₁.ApartmentMapFactorization B₃ (N ∘ M) g where
  target := b.target
  affineMap := b.affineMap.comp a.affineMap
  commutes x := by rw [Function.comp_apply, a.commutes, b.commutes, AffineMap.comp_apply]

/-- Two maps with the same semilinearity agree at every vertex of the base
apartment, once the range of the first lies in the range of the second. -/
theorem apply_apartmentMap_eq_of_isVertex
    (hcommon : ∀ x, B₁.HasCommonApartmentWith x)
    {φ : rationalPoints H → rationalPoints G}
    {M₁ M₂ : B₁.ReducedBuilding → B₂.ReducedBuilding}
    (h₁ : ∀ g y, M₁ (g • y) = φ g • M₁ y) (h₂ : ∀ g y, M₂ (g • y) = φ g • M₂ y)
    (hinj : Function.Injective M₂) (hrange : Set.range M₁ ⊆ Set.range M₂)
    {x : B₁.Apartment} (hx : AffineRootSystem.IsVertex B₁.affineRoots x) :
    M₁ (B₁.apartmentMap x) = M₂ (B₁.apartmentMap x) := by
  obtain ⟨y, hy⟩ := hrange ⟨B₁.apartmentMap x, rfl⟩
  have hfix : ∀ g : rationalPoints H, g ∈ B₁.sharpFixer {x} → g • y = y := by
    intro g hg
    apply hinj
    have hgx : g • B₁.apartmentMap x = B₁.apartmentMap x :=
      B₁.mem_fixer.mp (B₁.sharpFixer_le_fixer x hg)
    rw [h₂, hy, ← h₁, hgx]
  have hyx : y = B₁.apartmentMap x := by
    refine B₁.eq_of_fixed_of_sharpFixer_le (B₁.sharpFixer {x}) x le_rfl (hcommon _) ?_ y hfix
    rintro z ⟨w, rfl⟩ hw
    exact congrArg B₁.apartmentMap
      (B₁.apartment.eq_of_vertex_of_fixed_by_sharpFixer B₁.isConnectedReductive
        B₁.isMaximalSplitTorus hx hw)
  rw [← hy, hyx]

/-- Maps that are affine on the base apartment into one chart each and agree at the two
endpoints of a segment agree on the whole segment. -/
theorem apply_apartmentMap_lineMap_eq
    (R : B₂.MetricRealization)
    (hR : ∀ g, letI := R.metric; Isometry (B₂.translatedApartmentMap g))
    {M₁ M₂ : B₁.ReducedBuilding → B₂.ReducedBuilding}
    {g₁ g₂ : rationalPoints G} {a₁ a₂ : B₁.Apartment →ᵃ[ℝ] B₂.Apartment}
    (ha₁ : ∀ x, M₁ (B₁.apartmentMap x) = B₂.translatedApartmentMap g₁ (a₁ x))
    (ha₂ : ∀ x, M₂ (B₁.apartmentMap x) = B₂.translatedApartmentMap g₂ (a₂ x))
    {x y : B₁.Apartment} (hx : M₁ (B₁.apartmentMap x) = M₂ (B₁.apartmentMap x))
    (hy : M₁ (B₁.apartmentMap y) = M₂ (B₁.apartmentMap y)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    M₁ (B₁.apartmentMap (AffineMap.lineMap x y t)) =
      M₂ (B₁.apartmentMap (AffineMap.lineMap x y t)) := by
  rw [ha₁, ha₂] at hx hy
  rw [ha₁, ha₂, AffineMap.apply_lineMap, AffineMap.apply_lineMap]
  exact translatedApartmentMap_lineMap_eq R hR hx hy ht

/-- Agreement at `v + o` for `v` in a finite set extends to its convex hull. -/
theorem apply_apartmentMap_vadd_eq_of_mem_convexHull
    (R : B₂.MetricRealization)
    (hR : ∀ g, letI := R.metric; Isometry (B₂.translatedApartmentMap g))
    {M₁ M₂ : B₁.ReducedBuilding → B₂.ReducedBuilding}
    {g₁ g₂ : rationalPoints G} {a₁ a₂ : B₁.Apartment →ᵃ[ℝ] B₂.Apartment}
    (ha₁ : ∀ x, M₁ (B₁.apartmentMap x) = B₂.translatedApartmentMap g₁ (a₁ x))
    (ha₂ : ∀ x, M₂ (B₁.apartmentMap x) = B₂.translatedApartmentMap g₂ (a₂ x))
    (o : B₁.Apartment) (s : Finset (TranslationSpace B₁.i))
    (hs : ∀ v ∈ s, M₁ (B₁.apartmentMap (v +ᵥ o)) = M₂ (B₁.apartmentMap (v +ᵥ o)))
    {v : TranslationSpace B₁.i} (hv : v ∈ convexHull ℝ (s : Set (TranslationSpace B₁.i))) :
    M₁ (B₁.apartmentMap (v +ᵥ o)) = M₂ (B₁.apartmentMap (v +ᵥ o)) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hv
  | insert a s ha ih =>
    have hfa := hs a (Finset.mem_insert_self a s)
    have hfs : ∀ v ∈ s, M₁ (B₁.apartmentMap (v +ᵥ o)) = M₂ (B₁.apartmentMap (v +ᵥ o)) :=
      fun v hv => hs v (Finset.mem_insert_of_mem hv)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hv
      rw [hv]
      exact hfa
    · rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 hne), mem_convexJoin]
        at hv
      obtain ⟨a', ha', b, hb, hab⟩ := hv
      rw [Set.mem_singleton_iff] at ha'
      subst a'
      rw [segment_eq_image_lineMap] at hab
      obtain ⟨c, ⟨hc0, hc1⟩, rfl⟩ := hab
      have hvadd := AffineMap.lineMap_vadd_lineMap a b o o c
      rw [AffineMap.lineMap_same_apply] at hvadd
      rw [hvadd]
      exact apply_apartmentMap_lineMap_eq R hR ha₁ ha₂ hfa (ih hfs hb) ⟨hc0, hc1⟩

/-- **Rigidity of semilinear maps.** Let `M₁, M₂ : B(H) → B(G)` satisfy
`Mᵢ(g · y) = φ(g) · Mᵢ(y)` for one map `φ : H(K) → G(L)`, let `M₂` be injective with the
range of `M₁` contained in that of `M₂`, and let each `Mᵢ` be affine from the base apartment
`A(S)` into one apartment `gᵢ · A(S')`. If `B(H)` has common apartments and the affine roots of
`A(S)` form an affine root system, and `B(G)` has a metric realization with isometric
apartment charts, then `M₁ = M₂`. -/
theorem eq_of_semilinear_of_affine
    (hcommon : ∀ x, B₁.HasCommonApartmentWith x)
    (hΨ : AffineRootSystem.IsAffineRootSystemWithRankZero B₁.affineRoots)
    (R : B₂.MetricRealization)
    (hR : ∀ g, letI := R.metric; Isometry (B₂.translatedApartmentMap g))
    {φ : rationalPoints H → rationalPoints G}
    {M₁ M₂ : B₁.ReducedBuilding → B₂.ReducedBuilding}
    (h₁ : ∀ g y, M₁ (g • y) = φ g • M₁ y) (h₂ : ∀ g y, M₂ (g • y) = φ g • M₂ y)
    (hinj : Function.Injective M₂) (hrange : Set.range M₁ ⊆ Set.range M₂)
    (ha₁ : Nonempty (B₁.ApartmentMapFactorization B₂ M₁ 1))
    (ha₂ : Nonempty (B₁.ApartmentMapFactorization B₂ M₂ 1)) :
    M₁ = M₂ := by
  classical
  obtain ⟨⟨g₁, a₁, ha₁⟩⟩ := ha₁
  obtain ⟨⟨g₂, a₂, ha₂⟩⟩ := ha₂
  simp only [translatedApartmentMap_one] at ha₁ ha₂
  have := RootTranslationMetric.finiteDimensional B₁.i
  have hfacet : ∀ x : B₁.Apartment, M₁ (B₁.apartmentMap x) = M₂ (B₁.apartmentMap x) := by
    intro p
    let e : TranslationSpace B₁.i ≃ᵃ[ℝ] B₁.Apartment := AffineEquiv.vaddConst ℝ p
    have hΨ' := hΨ.transport e.symm
    have hconv := AffineRootSystem.convexHull_facetClosureVertexFinset hΨ' (e.symm p)
    have hpv : e.symm p ∈ convexHull ℝ
        (↑(AffineRootSystem.facetClosureVertexFinset hΨ' (e.symm p)) :
          Set (TranslationSpace B₁.i)) := by
      rw [hconv]
      exact AffineRootSystem.mem_facetClosure_self _ _
    have key := apply_apartmentMap_vadd_eq_of_mem_convexHull R hR ha₁ ha₂ p _
      (fun v hv => by
        rw [AffineRootSystem.mem_facetClosureVertexFinset] at hv
        have hev : e v = v +ᵥ p := rfl
        have hsymm : e.symm (e v) = v := e.symm_apply_apply v
        rw [← hev]
        apply apply_apartmentMap_eq_of_isVertex hcommon h₁ h₂ hinj hrange
        rw [← AffineRootSystem.isVertex_transportedRoots_iff e.symm B₁.affineRoots, hsymm]
        exact hv.2) hpv
    have hp' : e.symm p +ᵥ p = p := e.apply_symm_apply p
    rwa [hp'] at key
  funext y
  obtain ⟨g, x, rfl⟩ := B₁.exists_smul_apartmentMap y
  rw [h₁, h₂, hfacet]

end ValuationBuildingData

namespace KPBuildingAssignment

variable {𝔅 : KPBuildingAssignment.{u}}
  {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  {H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom H.X.hom] {hH : IsConnectedReductive H}
  {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom] {hG : IsConnectedReductive G}

/-- **Rigidity of semilinear maps between buildings of the assignment.** If Bruhat–Tits theory
is available for `H` over `K` and for `G` over `L`, two maps `M₁, M₂ : B(H) → B(G)` with the
same semilinearity `φ`, with `M₂` injective, `range M₁ ⊆ range M₂`, and each affine from the base
apartment of `B(H)` into one apartment of `B(G)`, are equal. -/
theorem IsAvailableFor.eq_of_semilinear_of_affine (h₁ : 𝔅.IsAvailableFor K H hH)
    (h₂ : 𝔅.IsAvailableFor L G hG)
    {φ : rationalPoints H → rationalPoints G}
    {M₁ M₂ : 𝔅.building K H hH → 𝔅.building L G hG}
    (hM₁ : ∀ g y, M₁ (g • y) = φ g • M₁ y) (hM₂ : ∀ g y, M₂ (g • y) = φ g • M₂ y)
    (hinj : Function.Injective M₂) (hrange : Set.range M₁ ⊆ Set.range M₂)
    (ha₁ : Nonempty ((𝔅.buildingData K H hH).ApartmentMapFactorization
      (𝔅.buildingData L G hG) M₁ 1))
    (ha₂ : Nonempty ((𝔅.buildingData K H hH).ApartmentMapFactorization
      (𝔅.buildingData L G hG) M₂ 1)) :
    M₁ = M₂ := by
  let D := 𝔅.datum K H hH
  have hcommon := D.realization.hasCommonApartmentWith_of_isBuilding
    h₁.existenceOfBuilding.building.isBuilding
  have hΨ := h₁.affineRootSystem.apartmentAxioms.isAffineRootSystem_affineRoots
  obtain ⟨R, hR⟩ := h₂.rootMetricRealization
  exact ValuationBuildingData.eq_of_semilinear_of_affine hcommon hΨ R hR hM₁ hM₂ hinj hrange
    ha₁ ha₂

end KPBuildingAssignment

end Langlands.Geometry.Building
