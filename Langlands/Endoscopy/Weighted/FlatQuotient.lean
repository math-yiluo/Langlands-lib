import Langlands.Endoscopy.Weighted.RealLattices
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Realization by projecting the space of cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CenterPresentation
open Submodule
open scoped TensorProduct

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {X Y W : Type*} [AddCommGroup X]
  [AddCommGroup Y] [Module ℚ Y] [AddCommGroup W] [Module ℚ W]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Before taking a quotient, the rational relation spaces cut out the flats by
orthogonality. The bottom relations generate the kernel of the rational projection. -/
structure FlatQuotient (P : CenterPresentation ι X W) (G : LeviSpaces ι V)
    (Y : Type*) [AddCommGroup Y] [Module ℚ Y] where
  a : X →+ Y
  F : Y →ₗ[ℚ] W
  onto : Function.Surjective F
  factors : ∀ x, P.q x = F (a x)
  kernel : LinearMap.ker F = span ℚ (a '' (P.relations ⊥ : Set X))
  e : ℝ ⊗[ℚ] Y ≃ₗ[ℝ] V
  flat : ∀ L, ((span ℚ (a '' (P.relations L : Set X))).baseChange ℝ).map e.toLinearMap =
    (G.flat L)ᗮ

namespace FlatQuotient
variable {P : CenterPresentation ι X W} {G : LeviSpaces ι V}

private theorem change_map (f : Y →ₗ[ℚ] W) (s : Set Y) :
    (span ℚ (f '' s)).baseChange ℝ = ((span ℚ s).baseChange ℝ).map (f.baseChange ℝ) := by
  rw [baseChange_span, baseChange_span, map_span, Set.image_image, Set.image_image]
  rfl

private theorem change_ker (f : Y →ₗ[ℚ] W) (h : Function.Surjective f) :
    LinearMap.ker (f.baseChange ℝ) = (LinearMap.ker f).baseChange ℝ := by
  ext x
  exact (lTensor_exact ℝ f.exact_subtype_ker_map h) x

variable [FiniteDimensional ℝ V]

private theorem project_image (L : ι) :
    ((G.flat L)ᗮ).map (G.flat ⊥).starProjection.toLinearMap = G.relative L := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨starProjection_apply_mem _ _, ?_⟩
    have hz := orthogonal_le (G.antitone (show ⊥ ≤ L from bot_le))
      ((G.flat ⊥).sub_starProjection_mem_orthogonal y)
    simpa using ((G.flat L)ᗮ.sub_mem hy hz)
  · intro hx
    exact ⟨x, hx.2, (starProjection_eq_self_iff.mpr hx.1)⟩

/-- Orthogonal projection onto the bottom flat descends to an injection on the
extended quotient. The image of each relation lattice spans the relative space. -/
def realization (C : P.FlatQuotient G Y) : P.Realization G := by
  let u := C.F.baseChange ℝ
  let p := (G.flat ⊥).starProjection.toLinearMap.comp C.e.toLinearMap
  have hk : LinearMap.ker p = LinearMap.ker u := by
    unfold u
    rw [change_ker C.F C.onto, C.kernel]
    apply (Submodule.map_injective_of_injective C.e.injective)
    rw [C.flat]
    change (LinearMap.ker (_ ∘ₗ C.e.toLinearMap)).map C.e.toLinearMap = _
    rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective C.e.surjective]
    exact ker_starProjection _
  have hsec := u.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective ℝ C.onto))
  let s := hsec.choose
  have hu (w) : u (s w) = w := LinearMap.congr_fun hsec.choose_spec w
  have hcomp : (p.comp s).comp u = p := by
    apply LinearMap.ext
    intro x
    change p (s (u x)) = p x
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hk, LinearMap.mem_ker, map_sub, hu, sub_self]
  refine ⟨p.comp s, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    exact (hu w).symm.trans (show s w ∈ LinearMap.ker u by rw [← hk]; exact hw)
  · intro L
    have hl : (P.lattice L : Set W) = C.F '' (C.a '' (P.relations L : Set X)) := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => C.factors x)
    rw [hl, change_map, ← Submodule.map_comp, hcomp]
    dsimp only [p]
    rw [Submodule.map_comp, C.flat, project_image]

end FlatQuotient
end Langlands.Endoscopy.Weighted.CenterPresentation
