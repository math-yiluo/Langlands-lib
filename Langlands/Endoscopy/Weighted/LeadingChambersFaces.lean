import Langlands.Endoscopy.Weighted.LeadingChambersLabels
import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Relative spaces and chambers of embedded faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.EmbeddedChambers

open GMFamily Classical
open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  (f : E →ₗᵢ[ℝ] E') (R : Finset E) (a : Submodule ℝ E) (F : Finset E)

local notation "ι" => (Function.Embedding.mk f f.injective)
local notation "A" => (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ)
local notation "U" => (a ⊓ (faceSpace R a F)ᗮ)
local notation "U'" => (A ⊓ (faceSpace (R.map ι) A (F.map ι))ᗮ)

/-- Taking the Levi roots of a face commutes with a linear isometric embedding. -/
theorem leviRoots_map : leviRoots (R.map ι) (F.map ι) = (leviRoots R F).map ι := by
  ext y
  constructor
  · intro hy
    obtain ⟨hr, hp, hn⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hr
    refine Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩, rfl⟩
    · exact fun h => hp ((Finset.mem_map' ι).mpr h)
    · exact fun h => hn (Finset.mem_map.mpr ⟨-x, h, map_neg f x⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hr, hp, hn⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨(Finset.mem_map' ι).mpr hr,
      fun h => hp ((Finset.mem_map' ι).mp h), ?_⟩
    change -f x ∉ F.map ι
    rw [← map_neg]
    exact fun h => hn ((Finset.mem_map' ι).mp h)

private theorem mem_faceSpace_add {x : E} {z : E'}
    (hz : z ∈ (LinearMap.range f.toLinearMap)ᗮ) (hx : x ∈ a) :
    f x + z ∈ faceSpace (R.map ι) A (F.map ι) ↔ x ∈ faceSpace R a F := by
  change f x + z ∈ A ⊓ centralSpace (leviRoots (R.map ι) (F.map ι)) ↔
    x ∈ a ⊓ centralSpace (leviRoots R F)
  have hv : f x + z ∈ A := Submodule.mem_sup.mpr ⟨_, ⟨x, hx, rfl⟩, _, hz, rfl⟩
  rw [Submodule.mem_inf, Submodule.mem_inf, and_iff_right hv, and_iff_right hx,
    leviRoots_map, mem_centralSpace_iff, mem_centralSpace_iff]
  have he (y : E) : ⟪f y, f x + z⟫ = ⟪y, x⟫ := by
    rw [inner_add_right, f.inner_map_map, show ⟪f y, z⟫ = 0 from hz _ ⟨y, rfl⟩, add_zero]
  constructor
  · intro h y hy
    rw [← he]
    exact h _ ((Finset.mem_map' ι).mpr hy)
  · intro h y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    exact (he w).trans (h w hw)

private theorem mem_relative {x : E} (hx : x ∈ U) : f x ∈ U' := by
  refine ⟨(le_sup_left : a.map f.toLinearMap ≤ A) ⟨x, hx.1, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy.1
  have hw' := (mem_faceSpace_add f R a F hz hw).mp hy
  change ⟪f w + z, f x⟫ = 0
  rw [inner_add_left, f.inner_map_map, hx.2 _ hw', real_inner_comm (f x) z, zero_add]
  exact hz _ ⟨x, rfl⟩

private theorem preimage_relative {y : E'} (hy : y ∈ U') : ∃ x ∈ U, f x = y := by
  obtain ⟨_, ⟨w, hw, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hy.1
  have hzF : z ∈ faceSpace (R.map ι) A (F.map ι) := by
    simpa only [map_zero, zero_add] using
      (mem_faceSpace_add f R a F hz a.zero_mem).mpr (Submodule.zero_mem _)
  have hz0 : z = 0 := by
    have he : ⟪z, f w + z⟫ = 0 := hy.2 _ hzF
    rw [inner_add_right, real_inner_comm (f w) z, show ⟪f w, z⟫ = 0 from hz _ ⟨w, rfl⟩,
      zero_add] at he
    exact inner_self_eq_zero.mp he
  subst z
  change f w + 0 ∈ U' at hy
  rw [add_zero] at hy
  refine ⟨w, ⟨hw, ?_⟩, (add_zero _).symm⟩
  intro v hv
  have hv' : f v ∈ faceSpace (R.map ι) A (F.map ι) := by
    simpa only [add_zero] using
      (mem_faceSpace_add f R a F (Submodule.zero_mem _) hv.1).mpr hv
  exact (f.inner_map_map v w).symm.trans (hy.2 _ hv')

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- Padding adds directions to the face space and the ambient flat equally. The relative
space therefore carries the original isometry, intertwining the orthogonal projections. -/
theorem exists_relative : ∃ g : ↥U ≃ₗᵢ[ℝ] ↥U', ∀ x : E,
    g ((U).orthogonalProjectionOnto x) = (U').orthogonalProjectionOnto (f x) := by
  let i : ↥U →ₗᵢ[ℝ] ↥U' :=
    { toFun := fun x => ⟨f x.val, mem_relative f R a F x.property⟩
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul f c x.val)
      norm_map' := fun x => f.norm_map x.val }
  have hi : Function.Surjective i := by
    intro y
    obtain ⟨x, hx, he⟩ := preimage_relative f R a F y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  refine ⟨LinearIsometryEquiv.ofSurjective i hi, fun x => Subtype.ext ?_⟩
  change f ((U).starProjection x) = (U').starProjection (f x)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact mem_relative f R a F ((U).orthogonalProjectionOnto x).property
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := preimage_relative f R a F hy
    rw [← map_sub, f.inner_map_map]
    exact (U).sub_starProjection_mem_orthogonal x w hw

/-- The chambers above an embedded face are exactly those above the original face. -/
def incidentEquiv : {P : parabolics R a // F ⊆ P.val} ≃
    {P : parabolics (R.map ι) A // F.map ι ⊆ P.val} :=
  (equiv f R a).subtypeEquiv fun P => by rw [equiv_apply, Finset.map_subset_map]

theorem incidentEquiv_apply (P : {P : parabolics R a // F ⊆ P.val}) :
    (incidentEquiv f R a F P).val.val = P.val.val.map ι := equiv_apply f R a P.val

variable {R a} {Q S : Finset E}

/-- A face refined by a set of Levi roots can be studied within the Levi by removing the
fixed positive roots `Q` from each incident chamber. -/
def refinementEquiv (hR : IsRootSet R) (hQ : Q ∈ faces R a) (hS : S ⊆ leviRoots R Q) :
    {P : parabolics R a // Q ∪ S ⊆ P.val} ≃ {P : parabolics (leviRoots R Q) a // S ⊆ P.val} where
  toFun P := ⟨⟨_, inter_leviRoots_mem_parabolics P.val.property⟩,
    Finset.subset_inter (Finset.subset_union_right.trans P.property) hS⟩
  invFun P := ⟨⟨_, union_mem_parabolics hR hQ P.val.property⟩,
    Finset.union_subset_union (Finset.Subset.refl _) P.property⟩
  left_inv P := by
    obtain ⟨p, -, hp⟩ := mem_parabolics_iff.mp P.val.property
    exact Subtype.ext (Subtype.ext (union_inter_leviRoots_of_subset ⟨p, hp⟩
      (Finset.subset_union_left.trans P.property)))
  right_inv P := Subtype.ext (Subtype.ext (union_inter_leviRoots_left P.val.property))

theorem refinementEquiv_apply (hR : IsRootSet R) (hQ : Q ∈ faces R a) (hS : S ⊆ leviRoots R Q)
    (P : {P : parabolics R a // Q ∪ S ⊆ P.val}) :
    Q ∪ (refinementEquiv hR hQ hS P).val.val = P.val.val :=
  congrArg (fun x => x.val.val) ((refinementEquiv hR hQ hS).symm_apply_apply P)

end Langlands.Endoscopy.Weighted.EmbeddedChambers

namespace Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic.FaceChambers

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GMFamily
open Classical EmbeddedChambers
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u w v v'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v₀ : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {J : Y.Parabolic T q}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type v'} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {R₀ F₀ : Finset E} {a : Submodule ℝ E} (X : J.FaceChambers R₀ a F₀)

include X

/-- The original chamber dictionary, with the face and the heights carried to the padded
space. Only the image of the old coordinates is used for the heights. -/
theorem exists_embedded (f : E →ₗᵢ[ℝ] E') :
    ∃ Z : J.FaceChambers (R₀.map ⟨f, f.injective⟩)
        (a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ) (F₀.map ⟨f, f.injective⟩),
      (∀ H, (Z.coord H).val = f (X.coord H).val) ∧
      ∀ c, (Z.chamber c).val.val = (X.chamber c).val.val.map ⟨f, f.injective⟩ := by
  obtain ⟨g, hg⟩ := exists_relative f R₀ a F₀
  let a' := a.map f.toLinearMap ⊔ (LinearMap.range f.toLinearMap)ᗮ
  let C := (f.toLinearMap.comp (a.subtype.comp X.coord)).codRestrict a'
    (fun H => (le_sup_left : a.map f.toLinearMap ≤ a') ⟨_, (X.coord H).property, rfl⟩)
  refine ⟨⟨X.chamber.trans (incidentEquiv f R₀ a F₀), C, g.symm.trans X.isometry, ?_⟩,
    fun _ => rfl, fun c => incidentEquiv_apply f R₀ a F₀ (X.chamber c)⟩
  intro H
  change X.isometry (g.symm ((a' ⊓ (faceSpace (R₀.map ⟨f, f.injective⟩) a' (F₀.map ⟨f, f.injective⟩))ᗮ).orthogonalProjectionOnto
    (f (X.coord H).val))) = _
  rw [← hg, g.symm_apply_apply, X.project]

/-- Recover the chamber dictionary inside the Levi of `Q` from the full dictionary
above `Q ∪ S₀`. The relative spaces agree because the Levi roots agree. -/
theorem exists_refined {Q S₀ : Finset E} (hR : IsRootSet R₀) (hQ : Q ∈ faces R₀ a)
    (hS : S₀ ⊆ leviRoots R₀ Q) (hF : F₀ = Q ∪ S₀) :
    ∃ Z : J.FaceChambers (leviRoots R₀ Q) a S₀, Z.coord = X.coord ∧
      ∀ c, Q ∪ (Z.chamber c).val.val = (X.chamber c).val.val := by
  subst F₀
  have hi : ∃ g : ↥(a ⊓ (faceSpace (leviRoots R₀ Q) a S₀)ᗮ) ≃ₗᵢ[ℝ] t.relative e S T,
      ∀ H, g ((a ⊓ (faceSpace (leviRoots R₀ Q) a S₀)ᗮ).orthogonalProjectionOnto (X.coord H : E)) =
        Y.M.project t e Y.height T H := by
    have he : faceSpace (leviRoots R₀ Q) a S₀ = faceSpace R₀ a (Q ∪ S₀) := by
      unfold faceSpace
      rw [GMFamily.leviRoots_union]
    rw [he]
    exact ⟨X.isometry, X.project⟩
  obtain ⟨g, hg⟩ := hi
  exact ⟨⟨X.chamber.trans (refinementEquiv hR hQ hS), X.coord, g, hg⟩, rfl,
    fun c => refinementEquiv_apply hR hQ hS (X.chamber c)⟩

end Langlands.Endoscopy.Weighted.Facet.Inherited.Parabolic.FaceChambers
