import Langlands.Geometry.Building.RankOneChart
import Langlands.Geometry.Building.ApartmentRootReflections
import Langlands.GroupScheme.Rational.RootRankOneFactorizationProof

/-! # Symmetries of the reduced building and of a rank-one apartment

* `B.facetTranslateEquiv g F`: the translate `g · F` of a building facet.
  Translation preserves the face relation, chambers and closed facets, so the number of chambers
  whose closure contains `g · y` equals the number for `y`
  (`ValuationBuildingData.ncard_chambers_smul`).
* `ValuationBuildingData.RankOneChart.exists_normalizer_coord_reflection`: in a rank-one chart,
  for every integer `m` some `n ∈ N(F)` acts on the apartment by `coord ↦ 2m - coord`, and
  `exists_normalizer_coord_translation`: some `n ∈ N(F)` acts by `coord ↦ coord + 2k`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : ValuationBuildingData G}

/-! ### Translating building facets -/

/-- `g · y` lies in the closure of `g · C` exactly when `y` lies in the closure of `C`. -/
theorem smul_mem_buildingFacetClosure_translateFacet_iff (g : rationalPoints G)
    (Cc : BuildingFacet B) (y : B.ReducedBuilding) :
    g • y ∈ B.buildingFacetClosure (B.facetTranslateEquiv g Cc) ↔ y ∈ B.buildingFacetClosure Cc := by
  constructor
  · rintro ⟨Fd, hFd, hy⟩
    refine ⟨B.facetTranslateEquiv g⁻¹ Fd, ?_, ?_⟩
    · have := B.facetPrecedes_translate g⁻¹ hFd
      rwa [B.facetTranslateEquiv_inv_apply] at this
    · exact ⟨g • y, hy, inv_smul_smul g y⟩
  · rintro ⟨Fd, hFd, hy⟩
    exact ⟨B.facetTranslateEquiv g Fd, B.facetPrecedes_translate g hFd, ⟨y, hy, rfl⟩⟩

theorem isChamber_translateFacet_iff (g : rationalPoints G) (Cc : BuildingFacet B) :
    B.IsChamber (B.facetTranslateEquiv g Cc).val ↔ B.IsChamber Cc.val := by
  constructor
  · intro h
    have h' : B.IsChamber (B.facetTranslateEquiv g⁻¹ (B.facetTranslateEquiv g Cc)).val :=
      IsChamber.smul B h g⁻¹
    rwa [B.facetTranslateEquiv_inv_apply] at h'
  · intro h
    exact IsChamber.smul B h g

/-- **Translation invariance of chamber counts.** The number of chambers whose closure contains
`g · y` is the number of chambers whose closure contains `y`. -/
theorem ncard_chambers_smul (g : rationalPoints G) (y : B.ReducedBuilding) :
    {C : BuildingFacet B | B.IsChamber C.val ∧ g • y ∈ B.buildingFacetClosure C}.ncard =
      {C : BuildingFacet B | B.IsChamber C.val ∧ y ∈ B.buildingFacetClosure C}.ncard := by
  have hset : {C : BuildingFacet B | B.IsChamber C.val ∧ g • y ∈ B.buildingFacetClosure C} =
      B.facetTranslateEquiv g '' {C : BuildingFacet B | B.IsChamber C.val ∧ y ∈ B.buildingFacetClosure C} := by
    ext C
    constructor
    · rintro ⟨hC, hy⟩
      refine ⟨B.facetTranslateEquiv g⁻¹ C, ⟨?_, ?_⟩, ?_⟩
      · exact (isChamber_translateFacet_iff g⁻¹ C).2 hC
      · have := (smul_mem_buildingFacetClosure_translateFacet_iff g⁻¹ C (g • y)).2 hy
        rwa [inv_smul_smul] at this
      · have := B.facetTranslateEquiv_inv_apply g⁻¹ C
        rwa [inv_inv] at this
    · rintro ⟨C', ⟨hC', hy⟩, rfl⟩
      exact ⟨(isChamber_translateFacet_iff g C').2 hC',
        (smul_mem_buildingFacetClosure_translateFacet_iff g C' y).2 hy⟩
  rw [hset, Set.InjOn.ncard_image]
  intro C₁ _ C₂ _ h
  rw [← B.facetTranslateEquiv_inv_apply g C₁, h, B.facetTranslateEquiv_inv_apply]

theorem isVertex_smul_iff (g : rationalPoints G) (y : B.ReducedBuilding) :
    B.IsVertex (g • y) ↔ B.IsVertex y := by
  constructor
  · rintro ⟨h, x, hx, hv⟩
    exact ⟨g⁻¹ * h, x, by rw [mul_smul, hx, inv_smul_smul], hv⟩
  · rintro ⟨h, x, hx, hv⟩
    exact ⟨g * h, x, by rw [mul_smul, hx], hv⟩

/-! ### Reflections and translations of a rank-one apartment -/

/-- **Reflections.** If the affine roots carry a rank-one chart, then under the apartment axioms,
for every integer `m` some `n ∈ N(F)` acts on the apartment by `coord ↦ 2m - coord`: the
reflection in an affine root vanishing at coordinate `m`, realized in `N(F)` because the
reflection-generated normalizer maps onto the affine Weyl group. -/
theorem RankOneChart.exists_normalizer_coord_reflection (hA : B.SatisfiesApartmentAxioms)
    (T : AffineRootSystem.RankOneChart B.affineRoots) (m : ℤ) :
    ∃ n : normalizerPoints B.i, ∀ z : B.Apartment, T.coord (n • z) = 2 * m - T.coord z := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  have hF : RelativeRoot.HasRankOneFactorization B.i :=
    rootRankOneFactorization F G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  obtain ⟨ψ, hψ, s, hs, hψv⟩ := T.exists_apply_eq m
  obtain ⟨v, hv⟩ := hA.isAffineRootSystem_affineRoots.exists_isCoroot ψ hψ
  obtain ⟨⟨n, hnR⟩, hn⟩ := B.reflectionWeylHom_surjective hA hF
    ⟨_, AffineRootSystem.affineReflection_mem_affineWeylGroup hψ hv⟩
  have hnact : B.apartment.normalizerAffineEquiv n = AffineRootSystem.affineReflection ψ hv.1 :=
    congrArg Subtype.val hn
  refine ⟨n, fun z => ?_⟩
  have hz : n • z = (-ψ z) • v +ᵥ z := by
    rw [← B.apartment.normalizerAffineEquiv_apply, hnact]
    rfl
  -- The linear part of `ψ` is `s` times that of the coordinate.
  have hlin : ψ.linear v = s * T.coord.linear v := by
    have h1 := AffineMap.linear_apply_vsub ψ (v +ᵥ z) z
    have h2 := AffineMap.linear_apply_vsub T.coord (v +ᵥ z) z
    rw [vadd_vsub] at h1 h2
    rw [h1, h2, hψv, hψv, vsub_eq_sub, vsub_eq_sub]
    ring
  have hcv : s * T.coord.linear v = 2 := by
    rw [← hlin]
    exact hv.1
  rw [hz, AffineMap.map_vadd, map_smul, smul_eq_mul, vadd_eq_add, hψv]
  have : (-(s * (T.coord z - m))) * T.coord.linear v = -(T.coord z - m) * (s * T.coord.linear v) := by
    ring
  rw [this, hcv]
  ring

/-- **Translations.** Under the same hypotheses, for every integer `k` some `n ∈ N(F)` acts on
the apartment by `coord ↦ coord + 2k`. -/
theorem RankOneChart.exists_normalizer_coord_translation (hA : B.SatisfiesApartmentAxioms)
    (T : AffineRootSystem.RankOneChart B.affineRoots) (k : ℤ) :
    ∃ n : normalizerPoints B.i, ∀ z : B.Apartment, T.coord (n • z) = T.coord z + 2 * k := by
  obtain ⟨n₀, h₀⟩ := RankOneChart.exists_normalizer_coord_reflection hA T 0
  obtain ⟨n₁, h₁⟩ := RankOneChart.exists_normalizer_coord_reflection hA T 1
  have ht : ∀ z : B.Apartment, T.coord ((n₁ * n₀) • z) = T.coord z + 2 := by
    intro z
    rw [mul_smul, h₁, h₀]
    push_cast
    ring
  have htinv : ∀ z : B.Apartment, T.coord ((n₁ * n₀)⁻¹ • z) = T.coord z - 2 := by
    intro z
    have := ht ((n₁ * n₀)⁻¹ • z)
    rw [smul_inv_smul] at this
    linarith
  refine ⟨(n₁ * n₀) ^ k, fun z => ?_⟩
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, mul_smul, ih, ht]
    push_cast
    ring
  | pred j ih =>
    rw [zpow_sub_one, mul_smul, ih, htinv]
    push_cast
    ring

end Langlands.Geometry.Building.ValuationBuildingData
