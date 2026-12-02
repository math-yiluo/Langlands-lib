import Langlands.Geometry.Building.TameDescent.WeilRestrictionApartment
import Langlands.Geometry.Building.ValuationBuildingChartIsoFieldRestriction

/-! # Rescaled affine roots and reduced building quotients -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.RootValuationTransport

open KPApartmentData

variable {k l : Type u} [Field k] [Field l]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of l))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {G : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ H} {j : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  (E : RootValuationTransport i j) (d : ℝ) (hd : 0 < d)
  {ω : kˣ → ℝ} {ν : lˣ → ℝ} (D : KPApartmentData j ν)
  (hω : ∀ ψ ∈ D.carrier, IsSplitTorusCompatible i ω (E.pullback d hd ψ))

local notation "P" => E.apartment d hd D hω
local notation "a" => E.apartmentAffineEquiv d hd D hω
local notation "θ" => E.points

private theorem sharpFixer_comap (x : (P).Apartment) :
    (D.sharpFixer {(a) x}).comap (θ).toMonoidHom = (P).sharpFixer {x} := by
  change (⨆ β : relativeRoots j, D.rootFixer β {(a) x}).comap (θ).toMonoidHom =
    ⨆ α : relativeRoots i, (P).rootFixer α {x}
  rw [comap_iSup_of_bijective _ (θ).bijective, ← E.rootsEquiv.surjective.iSup_comp]
  refine iSup_congr fun α => ?_
  rw [rootFixer_singleton, rootFixer_singleton]
  ext g
  simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, mul_zero, rootsEquiv_val] using
    E.mem_filtration_iff d hd D hω x α.val 0 g

private theorem apartmentAffineEquiv_congrNormalizer (n : normalizerPoints i)
    (x : (P).Apartment) :
    (a) (n • x) = ApartmentQuotient.congrNormalizer θ E.normalizer_iff n • (a) x := by
  have hn : E.normalizer n = ApartmentQuotient.congrNormalizer θ E.normalizer_iff n :=
    Subtype.ext (E.normalizer_val n)
  rw [← hn]
  exact E.apartmentAffineEquiv_smul d hd D hω n x

/-- The point and apartment comparisons identify the reduced building quotients. -/
def buildingEquiv : (P).ReducedBuilding ≃ D.ReducedBuilding :=
  congrBuildingEquiv (P) D θ (a) E.normalizer_iff
    (E.apartmentAffineEquiv_congrNormalizer d hd D hω) fun x g => by
      change g ∈ (D.sharpFixer {(a) x}).comap (θ).toMonoidHom ↔ g ∈ (P).sharpFixer {x}
      rw [E.sharpFixer_comap d hd D hω]

/-- The quotient equivalence sends a chart with label `g` to the chart with label `θ(g)`. -/
theorem buildingEquiv_smul_apartmentMap (g : rationalPoints H) (x : (P).Apartment) :
    E.buildingEquiv d hd D hω (g • (P).apartmentMap x) =
      θ g • D.apartmentMap ((a) x) := by
  change E.buildingEquiv d hd D hω (g • ApartmentQuotient.mk (P).sharpFixerFamily (1, x)) =
    θ g • ApartmentQuotient.mk D.sharpFixerFamily (1, (a) x)
  rw [ApartmentQuotient.smul_mk, ApartmentQuotient.smul_mk, mul_one, mul_one]
  rfl

/-- Upstairs affine functionals are obtained by changing the apartment coordinates and
multiplying the values by the depth scale. -/
def affineFunctionalEquiv : ((P).Apartment →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (D.Apartment →ᵃ[ℝ] ℝ) :=
  (AffineRootSystem.affineFunctionalTransport (a)).trans
    (LinearEquiv.smulOfNeZero ℝ (D.Apartment →ᵃ[ℝ] ℝ) d hd.ne')

local notation "F" => E.affineFunctionalEquiv d hd D hω

@[simp] theorem affineFunctionalEquiv_apply (ψ : (P).Apartment →ᵃ[ℝ] ℝ) (x : (P).Apartment) :
    (F) ψ ((a) x) = d * ψ x := by
  change d * ψ ((a).symm ((a) x)) = _
  rw [AffineEquiv.symm_apply_apply]

private theorem affineFunctionalEquiv_linear_iff (α : relativeRoots i)
    (ψ : (P).Apartment →ᵃ[ℝ] ℝ) :
    ((F) ψ).linear = rootForm j (E.rootsEquiv α) ↔ ψ.linear = rootForm i α := by
  have he (v : TranslationSpace i) :
      ((F) ψ).linear ((a).linear v) = d * ψ.linear v := by
    change (d • AffineRootSystem.affineFunctionalTransport (a) ψ).linear ((a).linear v) = _
    rw [AffineMap.smul_linear, LinearMap.smul_apply, smul_eq_mul,
      AffineRootSystem.affineFunctionalTransport_linear_apply]
  have hr (v : TranslationSpace i) :
      rootForm j (E.rootsEquiv α) ((a).linear v) = d * rootForm i α v :=
    E.rootForm_translationEquiv d hd α v
  constructor
  · intro h
    refine LinearMap.ext fun v => mul_left_cancel₀ hd.ne' ?_
    rw [← he, h, hr]
  · intro h
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (a).linear.surjective w
    rw [he, hr, h]

private theorem doubleRootGroupPoints_comap (α : relativeRoots i) :
    (doubleRootGroupPoints j (E.rootsEquiv α)).comap (θ).toMonoidHom =
      doubleRootGroupPoints i α := by
  have h₂ : E.chars (2 • α.val) = 2 • (E.rootsEquiv α).val := map_nsmul _ _ _
  have hroot : 2 • (E.rootsEquiv α).val ∈ relativeRoots j ↔
      2 • α.val ∈ relativeRoots i := h₂ ▸ E.root_iff _
  unfold doubleRootGroupPoints
  by_cases h : 2 • α.val ∈ relativeRoots i
  · rw [ite_eq_left h, ite_eq_left (hroot.2 h), ← h₂]
    ext g
    exact E.rootGroup_iff _ g
  · rw [ite_eq_right h, ite_eq_right (hroot.not.2 h)]
    ext g
    exact ⟨fun hg => (θ).injective (hg.trans (map_one θ).symm),
      fun hg => (congrArg θ hg).trans (map_one θ)⟩

private theorem affineRootGroup_comap {α : relativeRoots i}
    {ψ : (P).Apartment →ᵃ[ℝ] ℝ} (hψ : ψ.linear = rootForm i α) (x : (P).Apartment) :
    (D.affineRootGroup (E.rootsEquiv α) ((F) ψ)).comap (θ).toMonoidHom =
      (P).affineRootGroup α ψ := by
  rw [affineRootGroup_eq_filtration ((E.affineFunctionalEquiv_linear_iff d hd D hω α ψ).2 hψ) ((a) x),
    affineRootGroup_eq_filtration hψ x, affineFunctionalEquiv_apply]
  ext g
  exact E.mem_filtration_iff d hd D hω x α.val (ψ x) g

private theorem affineRootGroupPlus_comap {α : relativeRoots i}
    {ψ : (P).Apartment →ᵃ[ℝ] ℝ} (hψ : ψ.linear = rootForm i α) (x : (P).Apartment) :
    (D.affineRootGroupPlus (E.rootsEquiv α) ((F) ψ)).comap (θ).toMonoidHom =
      (P).affineRootGroupPlus α ψ := by
  ext g
  rw [Subgroup.mem_comap,
    mem_affineRootGroupPlus_iff ((E.affineFunctionalEquiv_linear_iff d hd D hω α ψ).2 hψ) ((a) x),
    mem_affineRootGroupPlus_iff hψ x, affineFunctionalEquiv_apply, rootsEquiv_val,
    ← E.pullback_apartmentAffineEquiv_val d hd D hω x]
  simp only [MulEquiv.coe_toMonoidHom, E.rootGroup_iff, pullback_apply]
  rw [← (rootDepthDiv d hd).lt_iff_lt, rootDepthDiv_mul]

/-- The rescaled affine functional comparison matches exactly the ordinary affine roots.
The filtration, its strict version and the double root groups are transported together. -/
theorem affineFunctionalEquiv_mem_affineRoots_iff (ψ : (P).Apartment →ᵃ[ℝ] ℝ) :
    (F) ψ ∈ D.affineRoots ↔ ψ ∈ (P).affineRoots := by
  obtain ⟨x⟩ : Nonempty (P).Apartment := inferInstance
  have hsub (α : relativeRoots i) (hψ : ψ.linear = rootForm i α) :
      ((D.affineRootGroup (E.rootsEquiv α) ((F) ψ) : Set (rationalPoints G)) ⊆
        (D.affineRootGroupPlus (E.rootsEquiv α) ((F) ψ) : Set (rationalPoints G)) *
          (doubleRootGroupPoints j (E.rootsEquiv α) : Set (rationalPoints G))) ↔
      (((P).affineRootGroup α ψ : Set (rationalPoints H)) ⊆
        ((P).affineRootGroupPlus α ψ : Set (rationalPoints H)) *
          (doubleRootGroupPoints i α : Set (rationalPoints H))) := by
    rw [← E.affineRootGroup_comap d hd D hω hψ x, ← E.affineRootGroupPlus_comap d hd D hω hψ x,
      ← E.doubleRootGroupPoints_comap α]
    exact (coe_comap_subset_mul_iff _ (θ).bijective _ _ _).symm
  constructor
  · rintro ⟨β, hβ, hb⟩
    obtain ⟨α, rfl⟩ := E.rootsEquiv.surjective β
    have ha := (E.affineFunctionalEquiv_linear_iff d hd D hω α ψ).1 hβ
    exact ⟨α, ha, (hsub α ha).not.1 hb⟩
  · rintro ⟨α, ha, hb⟩
    exact ⟨E.rootsEquiv α, (E.affineFunctionalEquiv_linear_iff d hd D hω α ψ).2 ha,
      (hsub α ha).not.2 hb⟩

private theorem facetRel_iff (x y : (P).Apartment) :
    AffineRootSystem.facetRel D.affineRoots ((a) x) ((a) y) ↔
      AffineRootSystem.facetRel (P).affineRoots x y := by
  have hsign (ψ : (P).Apartment →ᵃ[ℝ] ℝ) (z : (P).Apartment) :
      SignType.sign ((F) ψ ((a) z)) = SignType.sign (ψ z) := by
    rw [affineFunctionalEquiv_apply, sign_mul, sign_pos hd, one_mul]
  constructor
  · intro h ψ hψ
    have hh := h ((F) ψ) ((E.affineFunctionalEquiv_mem_affineRoots_iff d hd D hω ψ).2 hψ)
    simpa only [hsign] using hh
  · intro h ψ hψ
    obtain ⟨ζ, rfl⟩ := (F).surjective ψ
    simpa only [hsign] using h ζ ((E.affineFunctionalEquiv_mem_affineRoots_iff d hd D hω ζ).1 hψ)

/-- The positive rescaling preserves the signs that define the full apartment facets. -/
theorem isFacet_image_iff (X : Set (P).Apartment) :
    AffineRootSystem.IsFacet D.affineRoots ((a) '' X) ↔
      AffineRootSystem.IsFacet (P).affineRoots X := by
  have h (x : (P).Apartment) :
      (a) '' AffineRootSystem.facet (P).affineRoots x =
        AffineRootSystem.facet D.affineRoots ((a) x) := by
    ext y
    obtain ⟨z, rfl⟩ := (a).surjective y
    rw [(a).injective.mem_set_image, AffineRootSystem.mem_facet, AffineRootSystem.mem_facet,
      E.facetRel_iff d hd D hω]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (a).surjective y
    exact ⟨x, Set.image_injective.mpr (a).injective ((h x).trans hy)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(a) x, (h x).symm⟩

/-- The chart formula, derivative and facet comparison after identifying the rescaled class
with a given apartment class. -/
theorem exists_buildingEquiv_of_eq {D₀ : KPApartmentData i ω} (h : (P) = D₀) :
    ∃ (c : D₀.Apartment ≃ᵃ[ℝ] D.Apartment) (Φ : D₀.ReducedBuilding ≃ D.ReducedBuilding),
      c.linear = E.translationEquiv d hd ∧
      (∀ g x, Φ (g • D₀.apartmentMap x) = θ g • D.apartmentMap (c x)) ∧
      ∀ X, AffineRootSystem.IsFacet D.affineRoots (c '' X) ↔
        AffineRootSystem.IsFacet D₀.affineRoots X := by
  subst D₀
  exact ⟨(a), E.buildingEquiv d hd D hω, rfl, E.buildingEquiv_smul_apartmentMap d hd D hω,
    E.isFacet_image_iff d hd D hω⟩

end Langlands.Geometry.Building.RootValuationTransport
