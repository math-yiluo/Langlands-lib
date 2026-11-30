import Langlands.Geometry.Building.DepthZero.ReductiveSpecialFibreRoots
import Langlands.Geometry.Building.SU3Regression.DepthZeroStatements
import Langlands.Geometry.Building.SU3Regression.ReducedBuildingCounts

/-!
# The quasi-split `SU_3`: non-reductive special fibres at vertices

Proof of `SU3VertexNonReductiveStatement` (KP Corollary 3.2.6, Theorem 9.9.3(1)). If the
neutral special fibre at a facet `x = g · Fa` is connected reductive, every relative root of
`G` is the derivative of an affine root vanishing on `Fa`
(`KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive`). For
`SU_3`, with `Φ(S, G) = {a, -a, 2a, -2a}`, this fails off the hyperspecial vertices:

* `su3_not_isConnectedReductive_of_not_mem_orbit`: at an unramified base point `x₀`, the affine
  roots with derivative `a` are the `ψ` with `ψ(x₀) ∈ ℤ`. One of them vanishing at a point `z`
  puts `z` at an even coordinate of the chart `2 · a(· - x₀)`, and a translation in `N(F)`
  moves `x₀` to `z`. So a point of `x` outside the `G(F)`-orbit of `x₀` excludes reductivity.
* `su3_not_isConnectedReductive_of_isRamified`: at a ramified base point the affine roots with
  derivative `a` take values in `½ℤ` at `x₀` and those with derivative `2a` take values in
  `½ + ℤ`. No point `z` is a zero of both kinds, since that would force
  `2 · ψ₁(x₀) = ψ₂(x₀)`. So no nonempty facet has both `a` and `2a` as derivative roots.
* `su3VertexNonReductive` proves `SU3VertexNonReductiveStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

section SU3

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

/-- **Facets off the orbit of an unramified base point.** Let `x₀` be an unramified base point
of the apartment of KP building data of `SU_3` satisfying the group axioms. If the facet `x`
contains a point outside the `G(F)`-orbit of the image of `x₀`, the neutral special fibre at
`x` is not connected reductive. -/
theorem su3_not_isConnectedReductive_of_not_mem_orbit
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms) {x₀ : D.base.Apartment}
    (hx₀ : D.base.IsUnramifiedSU3BasePoint x₀)
    (x : BuildingFacet D.base.toValuationBuildingData) {y : D.base.ReducedBuilding}
    (hyx : y ∈ x.val)
    (hy : y ∉ MulAction.orbit
      (rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw))
      (D.base.apartmentMap x₀)) :
    ¬ IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre := by
  intro hred
  obtain ⟨g, Fa, hFa, hFc⟩ := x.2
  obtain ⟨-, ⟨a, hroots, -⟩, -⟩ := su3RelativeRoots F E H w hw D hD
  have ha : a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  obtain ⟨_, ψ, hψ, hlin, hzero⟩ :=
    KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive
      D hD x hred g Fa hFa hFc ha
  rw [hFc] at hyx
  obtain ⟨z, hz, rfl⟩ := hyx
  obtain ⟨-, -, n, hn⟩ := (hx₀ ψ).1 hψ
  set T := ValuationBuildingData.unramifiedSU3Chart hroots ha hx₀ with hT
  have hcoord : T.coord z = 2 * ((-n : ℤ) : ℝ) := by
    have e := D.base.affine_apply_eq ψ x₀ z
    rw [hzero z hz, hlin, hn] at e
    rw [hT, ValuationBuildingData.unramifiedSU3Chart_coord]
    push_cast
    linarith
  have hx₀c : T.coord x₀ = 0 := by
    rw [hT, ValuationBuildingData.unramifiedSU3Chart_coord, vsub_self, map_zero, mul_zero]
  obtain ⟨t, ht⟩ := ValuationBuildingData.RankOneChart.exists_normalizer_coord_translation
    hD.affineRootSystem.apartmentAxioms T (-n)
  have htz : t • x₀ = z := by
    apply T.coord_injective
    rw [ht, hx₀c, hcoord, zero_add]
  apply hy
  refine ⟨g * (t : rationalPoints (HermitianRoot.SchemeModel.groupScheme F E H w hw)), ?_⟩
  change (g * (t : rationalPoints _)) • D.base.apartmentMap x₀ = g • D.base.apartmentMap z
  rw [mul_smul, D.base.normalizer_smul_apartmentMap, htz]

/-- **Facets in the ramified case.** If `E/F` is ramified, the neutral special fibre at a
nonempty facet `x` of KP building data of `SU_3` satisfying the group axioms is not connected
reductive. -/
theorem su3_not_isConnectedReductive_of_isRamified
    (D : KPBuildingDatum (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (hD : D.SatisfiesGroupAxioms) (hr : IsRamifiedLocalQuadratic F E)
    (x : BuildingFacet D.base.toValuationBuildingData) {y : D.base.ReducedBuilding}
    (hyx : y ∈ x.val) :
    ¬ IsConnectedReductive (D.models.facetModels.model x).neutral.specialFibre := by
  intro hred
  obtain ⟨g, Fa, hFa, hFc⟩ := x.2
  obtain ⟨a, x₀, hroots, hx₀⟩ := (su3AffineRoots F E H w hw D hD).2 hr
  have ha : a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  have h2a : 2 • a ∈ relativeRoots D.base.i := by
    rw [hroots]
    simp
  have hsub := KPBuildingDatum.relativeRoots_subset_facetDerivativeRoots_of_isConnectedReductive
    D hD x hred g Fa hFa hFc
  obtain ⟨_, ψ₁, hψ₁, hlin₁, hzero₁⟩ := hsub ha
  obtain ⟨_, ψ₂, hψ₂, hlin₂, hzero₂⟩ := hsub h2a
  rw [hFc] at hyx
  obtain ⟨z, hz, -⟩ := hyx
  have hsurj := (D.base.rootForm_bijective_of_relativeRoots_eq hroots ha).2
  obtain ⟨b₁, hb₁, h₁⟩ := (hx₀ ψ₁).1 hψ₁
  obtain ⟨b₂, hb₂, h₂⟩ := (hx₀ ψ₂).1 hψ₂
  have hrf₁ : rootForm D.base.i b₁ = (1 : ℝ) • rootForm D.base.i ⟨a, ha⟩ := by
    rw [one_smul, ← hb₁, hlin₁]
  have hrf₂ : rootForm D.base.i b₂ = (2 : ℝ) • rootForm D.base.i ⟨a, ha⟩ := by
    rw [← hb₂, hlin₂]
    exact D.base.rootForm_of_eq_two_nsmul ha rfl
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, ψ₁ x₀ = (n : ℝ) / 2 := by
    rcases h₁ with ⟨-, hn⟩ | ⟨hb | hb, -⟩
    · exact hn
    · have := ValuationBuildingData.smul_eq_smul_of_surjective hsurj
        ((D.base.rootForm_of_eq_two_nsmul ha hb).symm.trans hrf₁)
      norm_num at this
    · have := ValuationBuildingData.smul_eq_smul_of_surjective hsurj
        ((D.base.rootForm_of_eq_neg_two_nsmul ha hb).symm.trans hrf₁)
      norm_num at this
  obtain ⟨n₂, hn₂⟩ : ∃ n : ℤ, ψ₂ x₀ = (n : ℝ) + 1 / 2 := by
    rcases h₂ with ⟨hb | hb, -⟩ | ⟨-, hn⟩
    · have := ValuationBuildingData.smul_eq_smul_of_surjective hsurj
        ((D.base.rootForm_of_eq_self ha hb).symm.trans hrf₂)
      norm_num at this
    · have := ValuationBuildingData.smul_eq_smul_of_surjective hsurj
        ((D.base.rootForm_of_eq_neg ha hb).symm.trans hrf₂)
      norm_num at this
    · exact hn
  have e₁ := D.base.affine_apply_eq ψ₁ x₀ z
  have e₂ := D.base.affine_apply_eq ψ₂ x₀ z
  rw [hzero₁ z hz, hn₁, hb₁, hrf₁] at e₁
  rw [hzero₂ z hz, hn₂, hb₂, hrf₂] at e₂
  simp only [LinearMap.smul_apply, smul_eq_mul] at e₁ e₂
  have hreal : ((2 * n₁ : ℤ) : ℝ) = ((2 * n₂ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 2 * n₁ = 2 * n₂ + 1 := Int.cast_injective hreal
  omega

end SU3

/-- **Non-reductive special fibres of `SU_3`** (KP Corollary 3.2.6, Theorem 9.9.3(1)). The
neutral special fibre at the facet of a vertex outside the orbit of an unramified base point
(unramified case), and at the facet of every vertex (ramified case), is not connected
reductive. -/
theorem su3VertexNonReductive : SU3VertexNonReductiveStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D hD
  exact ⟨fun _ x₀ hx₀ x _ _ hyx hy =>
      su3_not_isConnectedReductive_of_not_mem_orbit D hD hx₀ x hyx hy,
    fun hr x _ _ hyx => su3_not_isConnectedReductive_of_isRamified D hD hr x hyx⟩

end Langlands.Geometry.Building
