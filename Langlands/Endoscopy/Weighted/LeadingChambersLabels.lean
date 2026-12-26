import Langlands.Endoscopy.Weighted.ChamberRestriction
import Langlands.LinearAlgebra.GMFamiliesRoots

/-! # Labelling chambers by roots in a larger apartment -/

noncomputable section
namespace Langlands.GMFamily

open scoped RealInnerProductSpace
open Classical

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  {f : E →ₗᵢ[ℝ] E'} {R : Finset E} {S : Finset E'} {a : Submodule ℝ E} {b : Submodule ℝ E'}

/-- All labels in `S` whose restriction to the embedded space is represented by a root in `R`. -/
def rootLabels (f : E →ₗᵢ[ℝ] E') (S : Finset E') (R : Finset E) : Finset E' :=
  S.filter fun s => ∃ r ∈ R, ∀ x : E, ⟪s, f x⟫ = ⟪r, x⟫

theorem rootLabels_subset (f : E →ₗᵢ[ℝ] E') (S : Finset E') (R : Finset E) :
    rootLabels f S R ⊆ S := Finset.filter_subset _ _

/-- The labels include representatives for every root. The extra directions of the target
flat do not introduce any new values of the labelling forms. -/
structure LabelsChambers (f : E →ₗᵢ[ℝ] E') (R : Finset E) (a : Submodule ℝ E)
    (S : Finset E') (b : Submodule ℝ E') : Prop where
  cover : ∀ r ∈ R, ∃ s ∈ S, ∀ x : E, ⟪s, f x⟫ = ⟪r, x⟫
  maps : ∀ x ∈ a, f x ∈ b
  represents : ∀ y ∈ b, ∃ x ∈ a, ∀ s ∈ rootLabels f S R, ⟪s, y⟫ = ⟪s, f x⟫

namespace LabelsChambers

/-- With no extra directions it suffices to have representatives for all roots. -/
theorem of_map (f : E →ₗᵢ[ℝ] E') (a : Submodule ℝ E)
    (h : ∀ r ∈ R, ∃ s ∈ S, ∀ x : E, ⟪s, f x⟫ = ⟪r, x⟫) :
    LabelsChambers f R a S (a.map f.toLinearMap) where
  cover := h
  maps x hx := ⟨x, hx, rfl⟩
  represents _ hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, fun _ _ => rfl⟩

/-- For the embedded roots themselves the target flat can include all directions
perpendicular to the image. -/
theorem padded (f : E →ₗᵢ[ℝ] E') (R : Finset E) (a : Submodule ℝ E) :
    LabelsChambers f R a (R.map ⟨f, f.injective⟩)
      (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ) where
  cover r hr := ⟨f r, Finset.mem_map.mpr ⟨r, hr, rfl⟩, f.inner_map_map r⟩
  maps x hx := (le_sup_left : a.map f.toLinearMap ≤ _ ) ⟨x, hx, rfl⟩
  represents _ hy := by
    obtain ⟨_, ⟨x, hx, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    refine ⟨x, hx, fun s hs => ?_⟩
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp (rootLabels_subset _ _ _ hs)
    change ⟪f r, f x + z⟫ = ⟪f r, f x⟫
    rw [inner_add_right, show ⟪f r, z⟫ = 0 from hz _ ⟨r, rfl⟩, add_zero]

/-- Positivity of a label is positivity of its restriction. -/
theorem posSet (f : E →ₗᵢ[ℝ] E') (S : Finset E') (R : Finset E) (x : E) :
    rootLabels f S (GMFamily.posSet R x) = GMFamily.posSet (rootLabels f S R) (f x) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs, r, hr, he⟩ := Finset.mem_filter.mp hs
    obtain ⟨hr, hx⟩ := mem_posSet.mp hr
    exact mem_posSet.mpr ⟨Finset.mem_filter.mpr ⟨hs, r, hr, he⟩, (he x).symm ▸ hx⟩
  · intro hs
    obtain ⟨hs, hx⟩ := mem_posSet.mp hs
    obtain ⟨hs, r, hr, he⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs, r, mem_posSet.mpr ⟨hr, (he x) ▸ hx⟩, he⟩

theorem rootLabels_map (f : E →ₗᵢ[ℝ] E') {P : Finset E} (hp : P ⊆ R) :
    rootLabels f (R.map ⟨f, f.injective⟩) P = P.map ⟨f, f.injective⟩ := by
  ext s
  constructor
  · intro hs
    obtain ⟨hs, r, hr, he⟩ := Finset.mem_filter.mp hs
    obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hs
    have h : r' = r := ext_inner_right ℝ (fun x => (f.inner_map_map r' x).symm.trans (he x))
    exact Finset.mem_map.mpr ⟨r, hr, by rw [h]⟩
  · intro hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨r, hp hr, rfl⟩, r, hr, f.inner_map_map r⟩

variable (h : LabelsChambers f R a S b)
include h

theorem subset_iff {P Q : Finset E} (hp : P ⊆ R) :
    rootLabels f S P ⊆ rootLabels f S Q ↔ P ⊆ Q := by
  constructor
  · intro hsub r hr
    obtain ⟨s, hs, he⟩ := h.cover r (hp hr)
    obtain ⟨_, r', hr', he'⟩ := Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨hs, r, hr, he⟩))
    have : r = r' := ext_inner_right ℝ (fun x => (he x).symm.trans (he' x))
    exact this.symm ▸ hr'
  · intro hsub s hs
    obtain ⟨hs, r, hr, he⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs, r, hsub hr, he⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

theorem regular {x : E} (hx : IsRegular R a x) : IsRegular (rootLabels f S R) b (f x) := by
  refine ⟨h.maps x hx.1, fun s hs hn he => hn ?_⟩
  obtain ⟨_, r, hr, hrx⟩ := Finset.mem_filter.mp hs
  have hz : restrictedRoot a r = 0 := by
    by_contra hn'
    exact hx.2 r hr hn' ((hrx x).symm.trans he)
  rw [restrictedRoot_eq_zero_iff_forall_inner] at hz ⊢
  intro y hy
  obtain ⟨z, hz', he'⟩ := h.represents y hy
  exact (he' s hs).trans ((hrx z).trans (hz z hz'))

theorem mem {P : Finset E} (hp : P ∈ parabolics R a) :
    rootLabels f S P ∈ parabolics (rootLabels f S R) b := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hp
  exact mem_parabolics_iff.mpr ⟨f x, h.regular hx, posSet _ _ _ _⟩

theorem exists_preimage {Q : Finset E'} (hq : Q ∈ parabolics (rootLabels f S R) b) :
    ∃ P ∈ parabolics R a, rootLabels f S P = Q := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hq
  obtain ⟨x, hx, he⟩ := h.represents y hy.1
  have hx' : IsRegular R a x := by
    refine ⟨hx, fun r hr hn he' => ?_⟩
    obtain ⟨s, hs, hrx⟩ := h.cover r hr
    have hsl : s ∈ rootLabels f S R := Finset.mem_filter.mpr ⟨hs, r, hr, hrx⟩
    apply hy.2 s hsl _ ((he _ hsl).trans ((hrx x).trans he'))
    intro hz
    apply hn
    rw [restrictedRoot_eq_zero_iff_forall_inner] at hz ⊢
    exact fun z hz' => (hrx z).symm.trans (hz _ (h.maps _ hz'))
  refine ⟨_, mem_parabolics_iff.mpr ⟨x, hx', rfl⟩, ?_⟩
  rw [posSet]
  ext s
  simp only [mem_posSet]
  exact and_congr_right fun hs => by rw [he s hs]

/-- The chamber equivalence induced by taking all labels of each positive root. -/
def equiv : parabolics R a ≃ parabolics (rootLabels f S R) b :=
  Equiv.ofBijective (fun P => ⟨_, h.mem P.property⟩) (by
    constructor
    · intro P Q he
      have he' : rootLabels f S P.val = rootLabels f S Q.val := congrArg Subtype.val he
      apply Subtype.ext
      exact Finset.Subset.antisymm
        ((h.subset_iff (Finset.mem_powerset.mp (Finset.mem_filter.mp P.property).1)).mp he'.le)
        ((h.subset_iff (Finset.mem_powerset.mp (Finset.mem_filter.mp Q.property).1)).mp he'.ge)
    · intro Q
      obtain ⟨P, hp, he⟩ := h.exists_preimage Q.property
      exact ⟨⟨P, hp⟩, Subtype.ext he⟩)

theorem equiv_apply (P : parabolics R a) : (h.equiv P).val = rootLabels f S P.val := rfl

end LabelsChambers
end Langlands.GMFamily

namespace Langlands.Endoscopy.Weighted

open GMFamily Classical
open scoped RealInnerProductSpace

namespace EmbeddedChambers

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  (f : E →ₗᵢ[ℝ] E') (R : Finset E) (a : Submodule ℝ E)

local notation "ι" => (Function.Embedding.mk f f.injective)
local notation "A" => (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ)

/-- Positive roots at a point of the embedded space are the embedded positive roots. -/
theorem posSet_map (x : E) : posSet (R.map ι) (f x) = (posSet R x).map ι := by
  have hs : posSet R x ⊆ R := Finset.filter_subset _ _
  have he := LabelsChambers.posSet f (R.map ι) R x
  rwa [LabelsChambers.rootLabels_map f (Finset.Subset.refl R),
    LabelsChambers.rootLabels_map f hs, eq_comm] at he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- Chambers are transported unchanged by embedding and adding perpendicular directions. -/
def equiv : parabolics R a ≃ parabolics (R.map ι) A :=
  (LabelsChambers.padded f R a).equiv.trans
    ((Equiv.refl _).subtypeEquiv (by
      intro P
      rw [LabelsChambers.rootLabels_map f (Finset.Subset.refl R)]
      rfl))

theorem equiv_apply (P : parabolics R a) : (equiv f R a P).val = P.val.map ι :=
  LabelsChambers.rootLabels_map f (Finset.mem_powerset.mp (Finset.mem_filter.mp P.property).1)

theorem mem_iff {P : Finset E} : P.map ι ∈ parabolics (R.map ι) A ↔ P ∈ parabolics R a := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := (equiv f R a).surjective ⟨P.map ι, h⟩
    have hqp : Q.val.map ι = P.map ι := (equiv_apply f R a Q).symm.trans (congrArg Subtype.val hQ)
    exact (Finset.map_injective ι hqp) ▸ Q.property
  · intro h
    rw [← show (equiv f R a ⟨P, h⟩).val = P.map ι from equiv_apply f R a _]
    exact (equiv f R a ⟨P, h⟩).property

theorem exists_map {P : Finset E'} (hp : P ∈ parabolics (R.map ι) A) :
    ∃ Q ∈ parabolics R a, P = Q.map ι := by
  obtain ⟨Q, hQ⟩ := (equiv f R a).surjective ⟨P, hp⟩
  exact ⟨Q.val, Q.property, (congrArg Subtype.val hQ).symm.trans (equiv_apply f R a Q)⟩

/-- Positivity of a family is preserved on the padded flat whenever its chamber values
are transported by the embedding. -/
theorem positive (hr : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} {Z : Finset E' → ↥A} (hy : IsPositiveOrthogonalSet R a Y)
    (hz : ∀ P ∈ parabolics R a, (Z (P.map ι)).val = f (Y P).val) :
    IsPositiveOrthogonalSet (R.map ι) A Z := by
  apply SupportsChambers.positive
  intro p P hp hsub Q hq
  obtain ⟨P, hp₀, rfl⟩ := exists_map f R a hp
  obtain ⟨Q, hq₀, rfl⟩ := exists_map f R a hq
  obtain ⟨_, ⟨x, hx, rfl⟩, z, hzo, he⟩ := Submodule.mem_sup.mp p.property
  have pairing (r : E) : ⟪f r, p.val⟫ = ⟪r, x⟫ := by
    rw [← he, inner_add_right, show ⟪f r, z⟫ = 0 from hzo _ ⟨r, rfl⟩, add_zero]
    exact f.inner_map_map _ _
  have hs : posSet R x ⊆ P := by
    intro r hr'
    obtain ⟨hr', hxr⟩ := mem_posSet.mp hr'
    have hfr : f r ∈ P.map ι := hsub (mem_posSet.mpr
      ⟨Finset.mem_map.mpr ⟨r, hr', rfl⟩, by rw [pairing]; exact hxr⟩)
    exact (Finset.mem_map' ι).mp hfr
  rw [Submodule.coe_inner, Submodule.coe_inner, hz Q hq₀, hz P hp₀,
    real_inner_comm, pairing, real_inner_comm (f _) _, pairing, real_inner_comm x _,
    real_inner_comm x _]
  exact SupportsChambers.of_positive hr ha hy ⟨x, hx⟩ P hp₀ hs Q hq₀

end EmbeddedChambers
end Langlands.Endoscopy.Weighted
