import Langlands.Algebra.FiniteCenterProjector
import Langlands.Algebra.HarishChandra.RootKernelEigenvector
import Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness

/-! # Separation of a character from an action of the center -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCenterAction
open Langlands.Algebra
open private finiteOrbit_of_finiteAlgHom from
  Langlands.Representation.RealReductive.ZeroLeviCenterFiniteness
universe u w
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  (ρ : B →ₐ[ℂ] Module.End ℂ V) (χ : B →ₐ[ℂ] ℂ)

/-- An element acting by one at the character and by zero on the module. -/
def Separates : Prop := ∃ z, χ z = 1 ∧ ρ z = 0

theorem finite_range (p : A →ₐ[ℂ] B) (hp : p.Finite) (ψ : A →ₐ[ℂ] ℂ)
    (h : ∀ a x, ρ (p a) x = ψ a • x) : FiniteDimensional ℂ ρ.range := by
  let r := (Algebra.lmul ℂ (Module.End ℂ V)).comp ρ
  have hs (a : A) : r (p a) 1 = ψ a • 1 := by
    change ρ (p a) * 1 = _
    rw [mul_one]
    exact LinearMap.ext (h a)
  have ht := finiteOrbit_of_finiteAlgHom p hp r 1 ψ hs
  let S := Submodule.span ℂ (Set.range fun b : B => r b 1)
  have hi : ρ.range.toSubmodule ≤ S := by
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span ⟨b,mul_one (ρ b)⟩
  exact Submodule.finiteDimensional_of_le hi

private theorem eigenvector_of_primary (hρ : FiniteDimensional ℂ ρ.range)
    {e : B} (hr : LinearMap.range (ρ e) = characterPrimarySubmodule ρ χ)
    (hne : ρ e ≠ 0) : ∃ x : V, x ≠ 0 ∧ ∀ b, ρ b x = χ b • x := by
  obtain ⟨y,hy⟩ : ∃ y, ρ e y ≠ 0 := by
    by_contra! hz
    exact hne (LinearMap.ext hz)
  let f : ρ.range →ₗ[ℂ] V :=
    { toFun t := t.val (ρ e y)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let S := LinearMap.range f
  have hS (b : B) : ρ b (ρ e y) ∈ S := ⟨ρ.rangeRestrict b,rfl⟩
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr (by
    intro h
    apply hy
    have ht := hS 1
    rwa [map_one,Module.End.one_apply,h,Submodule.mem_bot] at ht)
  have hs (b : B) : ∀ x ∈ S, ρ b x ∈ S := by
    rintro _ ⟨⟨_,a,rfl⟩,rfl⟩
    change ρ b (ρ a (ρ e y)) ∈ S
    rw [← Module.End.mul_apply,← map_mul]
    exact hS _
  let g (b : B) : Module.End ℂ S := (ρ b).restrict (hs b)
  have hg (a b : B) : Commute (g a) (g b) := by
    show g a * g b = g b * g a
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ρ a (ρ b x.val) = ρ b (ρ a x.val)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]
  obtain ⟨x,hx,hg'⟩ := HarishChandra.exists_common_eigenvector_of_finrank_eq _ S g hg rfl
  have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have he : x.val ∈ characterPrimarySubmodule ρ χ := by
    rw [← hr]
    obtain ⟨⟨_,a,rfl⟩,ha⟩ := x.property
    refine ⟨ρ a y,?_⟩
    change ρ a (ρ e y) = x.val at ha
    rw [← ha,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]
  refine ⟨x.val,hn,fun b => ?_⟩
  obtain ⟨c,hc⟩ := hg' b
  have hc' : ρ b x.val = c • x.val := congrArg Subtype.val hc
  suffices c = χ b by rwa [← this]
  by_contra h
  apply hn
  rw [← Submodule.mem_bot (R := ℂ),← ((ρ b).disjoint_genEigenspace h ⊤ ⊤).eq_bot]
  exact ⟨Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hc'),
    (iInf_le (fun a => (ρ a).maxGenEigenspace (χ a)) b : characterPrimarySubmodule ρ χ ≤ _) he⟩

theorem separates_iff (hρ : FiniteDimensional ℂ ρ.range) :
    Separates ρ χ ↔ ¬ ∃ x : V, x ≠ 0 ∧ ∀ b, ρ b x = χ b • x := by
  constructor
  · rintro ⟨z,hz,he⟩ ⟨x,hx,h⟩
    have hx' := h z
    rw [he,hz,LinearMap.zero_apply,one_smul] at hx'
    exact hx hx'.symm
  · intro h
    obtain ⟨e,_,he,hr,_⟩ := exists_characterProjector_of_finiteDimensional_range
      ρ χ (fun _ : Empty => χ) hρ
    exact ⟨e,he,Classical.byContradiction fun hn => h (eigenvector_of_primary ρ χ hρ hr hn)⟩

end Langlands.RealReductive.VoganCenterAction
