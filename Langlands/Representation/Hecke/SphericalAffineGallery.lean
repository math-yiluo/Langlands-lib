import Langlands.Representation.Hecke.SphericalGallery
import Langlands.Geometry.Building.AffineChamberFreeness
import Langlands.Geometry.Building.ReflectionGalleryFreeness
import Langlands.Geometry.Building.AffineReflectionGalleryGeometry
import Langlands.Geometry.Building.AffineChamberWallComparisonStatement

/-! # The gallery of an affine Weyl group -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open Geometry.Building Geometry.Building.AffineRootSystem
open Geometry.Building.AffineRootSystem.GalleryGeometry

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} (hΨ : IsLocallyFiniteReflectionArrangement Ψ)

include hΨ in
theorem separates_iff {ψ : A →ᵃ[ℝ] ℝ} (hψ : ψ ∈ Ψ) {v : V} (hv : IsCoroot Ψ ψ v)
    (x y : A) : reflectionSeparates Ψ (affineReflection ψ hv.1) x y ↔ ψ x * ψ y < 0 := by
  refine ⟨?_, fun h => ⟨ψ, hψ, v, hv, rfl, h⟩⟩
  rintro ⟨η, _, w, hw, heq, h⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_of_affineReflection_eq (hΨ.linear_ne_zero ψ hψ)
    hv.1 hw.1 heq.symm
  change a * ψ x * (a * ψ y) < 0 at h
  by_contra! h'
  rw [show a * ψ x * (a * ψ y) = a ^ 2 * (ψ x * ψ y) by ring] at h
  exact h.not_ge (mul_nonneg (sq_nonneg _) h')

private theorem sign_toggle {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x * z < 0 ↔ (x * y < 0 ↔ ¬ y * z < 0) := by
  simp only [mul_neg_iff]
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with h' | h' <;>
    rcases hz.lt_or_gt with h'' | h'' <;>
    simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt]

include hΨ in
private theorem toggle_separates {x y z : A} (hx : IsRegular Ψ x) (hy : IsRegular Ψ y)
    (hz : IsRegular Ψ z) (r : A ≃ᵃ[ℝ] A) :
    reflectionSeparates Ψ r x z ↔ (reflectionSeparates Ψ r x y ↔ ¬reflectionSeparates Ψ r y z) := by
  by_cases hr : ∃ ψ ∈ Ψ, ∃ (v : V) (hv : IsCoroot Ψ ψ v), r = affineReflection ψ hv.1
  · obtain ⟨ψ, hψ, v, hv, rfl⟩ := hr
    simp only [separates_iff hΨ hψ hv]
    exact sign_toggle (hx _ hψ) (hy _ hψ) (hz _ hψ)
  · have h (x y : A) : ¬reflectionSeparates Ψ r x y := by
      rintro ⟨ψ, hψ, v, hv, he, _⟩
      exact hr ⟨ψ, hψ, v, hv, he⟩
    simp [h]

include hΨ in
private theorem finite_cross (x y : A) :
    {r : affineWeylGroup Ψ | reflectionSeparates Ψ r.val x y}.Finite := by
  let R := separatingRoots Ψ x y
  let f : R → affineWeylGroup Ψ := fun ψ =>
    ⟨_, affineReflection_mem_affineWeylGroup ψ.property.1
      (hΨ.exists_isCoroot ψ.val ψ.property.1).choose_spec⟩
  have : Finite R := (finite_separatingRoots hΨ x y).to_subtype
  refine (Set.finite_range f).subset ?_
  rintro r ⟨ψ, hψ, v, hv, heq, h⟩
  refine ⟨⟨ψ, hψ, h⟩, Subtype.ext ?_⟩
  have he := isCoroot_unique hΨ hv (hΨ.exists_isCoroot ψ hψ).choose_spec
  subst v
  exact heq.symm

variable {p : A} (hp : IsRegular Ψ p)

include hΨ hp in
private theorem exists_separator (w : affineWeylGroup Ψ) (hw : w ≠ 1) :
    (separatingRoots Ψ p (w.val p)).Nonempty := by
  have hst := affineWeylGroup_le_rootStabilizer Ψ w.property
  have hwp := hp.apply hst
  by_contra hn
  have h : facetRel Ψ p (w.val p) := fun ψ hψ =>
    sign_eq_of_not_mul_neg (hp _ hψ) (hwp _ hψ) (fun h => hn ⟨ψ, hψ, h⟩)
  let C : Chambers Ψ := ⟨facet Ψ p, p, hp, rfl⟩
  apply hw
  refine chamber_stabilizer_eq_one ReflectionGallery.reflectionGalleryFreeness C
    (mem_facet_self Ψ p) (affineReflectionGalleryGeometry V A Ψ hΨ p hp).1 w ?_
  change w.val '' facet Ψ p = facet Ψ p
  ext x
  obtain ⟨x, rfl⟩ := w.val.surjective x
  have hx : w.val x ∈ w.val '' facet Ψ p ↔ x ∈ facet Ψ p := by
    simp only [Set.mem_image, w.val.injective.eq_iff, exists_eq_right]
  rw [hx, mem_facet, mem_facet, ← facetRel_apply_iff hst p x]
  exact ⟨fun h' => (facetRel_equivalence Ψ).trans h h',
    fun h' => (facetRel_equivalence Ψ).trans ((facetRel_equivalence Ψ).symm h) h'⟩

/-- Index the chambers from the regular point `p` using the affine Weyl group. -/
def affineGallery : Gallery (affineWeylGroup Ψ) where
  cross x y := {r | reflectionSeparates Ψ r.val (x.val p) (y.val p)}
  finite x y := finite_cross hΨ _ _
  left g x y r := reflectionSeparates_apply_iff
    (affineWeylGroup_le_rootStabilizer Ψ g.property) r.val _ _
  toggle x y z r := toggle_separates hΨ
    (hp.apply (affineWeylGroup_le_rootStabilizer Ψ x.property))
    (hp.apply (affineWeylGroup_le_rootStabilizer Ψ y.property))
    (hp.apply (affineWeylGroup_le_rootStabilizer Ψ z.property)) _
  step y hy := by
    obtain ⟨ψ, hψ, v, hv, hs, he⟩ := exists_wall hΨ hp
      (hp.apply (affineWeylGroup_le_rootStabilizer Ψ y.property)) (exists_separator hΨ hp y hy)
    let s : affineWeylGroup Ψ := ⟨_, affineReflection_mem_affineWeylGroup hψ hv⟩
    refine ⟨s, ⟨ψ, hψ, v, hv, rfl, he⟩, Subtype.ext (affineReflection_mul_self _ _), ?_⟩
    ext r
    exact ⟨fun h => Subtype.ext (hs.2 _ h), fun h => by
      rw [Set.mem_singleton_iff] at h
      subst r
      exact hs.1⟩

theorem simple_iff_wall (s : affineWeylGroup Ψ) :
    (affineGallery hΨ hp).Simple s ↔ s.val ∈ wallReflections Ψ p := by
  constructor
  · rintro ⟨_, he⟩
    refine ⟨show s ∈ (affineGallery hΨ hp).cross 1 s by rw [he]; exact Set.mem_singleton _, ?_⟩
    intro t ht
    let r : affineWeylGroup Ψ := ⟨t, reflectionSeparates_mem_affineWeylGroup ht⟩
    have hr : r ∈ (affineGallery hΨ hp).cross 1 s := ht
    rw [he, Set.mem_singleton_iff] at hr
    exact congrArg Subtype.val hr
  · intro h
    obtain ⟨ψ, _, v, hv, he, _⟩ := h.1
    refine ⟨Subtype.ext (show s.val * s.val = 1 by rw [he, affineReflection_mul_self]), ?_⟩
    ext r
    rw [Set.mem_singleton_iff]
    exact ⟨fun hr => Subtype.ext (h.2 _ hr), fun he => he.symm ▸
      (show s ∈ (affineGallery hΨ hp).cross 1 s from h.1)⟩

end Langlands.Hecke.SphericalTranslation
