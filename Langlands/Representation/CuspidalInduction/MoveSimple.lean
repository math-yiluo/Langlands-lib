import Langlands.Representation.CuspidalInduction.FirstAverage
/-! Transport simple subrepresentations and selected terms by group
elements. The translate need not be isomorphic as a K-module. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w z
namespace Carries
variable {G : Type u} [Group G] {H : Type v} [Group H]
    {V : Type w} [AddCommGroup V] [Module κ V]
    {W : Type z} [AddCommGroup W] [Module κ W]
    {π : Representation κ G V} {σ : Representation κ H W}
    {a : V ≃ₗ[κ] W} (h : Carries π σ a)

def shift (M : Subrepresentation π) : Subrepresentation σ where
  toSubmodule := M.toSubmodule.map a.toLinearMap
  apply_mem_toSubmodule := by
    rintro g _ ⟨v,hv,rfl⟩
    obtain ⟨k,hk⟩ := h.rev g
    exact ⟨_,M.apply_mem_toSubmodule k hv,hk v⟩

theorem back (M : Subrepresentation π) : h.symm.shift (h.shift M) = M := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    change a.symm (a v) ∈ M
    rwa [LinearEquiv.symm_apply_apply]
  intro v hv
  exact ⟨a v,⟨v,hv,rfl⟩,a.symm_apply_apply _⟩

def subIso : Subrepresentation π ≃o Subrepresentation σ where
  toFun := h.shift
  invFun := h.symm.shift
  left_inv := h.back
  right_inv := h.symm.back
  map_rel_iff' := by
    intro M N
    constructor
    · intro sub
      have b : h.symm.shift (h.shift M) ≤ h.symm.shift (h.shift N) :=
        Submodule.map_mono (show (h.shift M).toSubmodule ≤ (h.shift N).toSubmodule from sub)
      rwa [h.back,h.back] at b
    exact fun sub => Submodule.map_mono (show M.toSubmodule ≤ N.toSubmodule from sub)

theorem atom {M : Subrepresentation π} (hm : IsAtom M) : IsAtom (h.shift M) :=
  (h.subIso.isAtom_iff _).mpr hm

end Carries

namespace Layer
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {K : Subgroup G} {I : Type w}
    (F : Layer π K I)

theorem pull_atom {m : G} {i j : I}
    (move : (F.D i).Moves (F.D j) m⁻¹)
    (old : ∀ v, π m⁻¹ (F.R i v) = F.R j (π m⁻¹ v))
    (M : Subrepresentation (π.comp K.subtype)) (simple : IsAtom M)
    (in_old : M.toSubmodule ≤ (F.R i).range) (pure : M.toSubmodule ≤ (F.D i).space) :
    ∃ M₀ : Subrepresentation (π.comp K.subtype), IsAtom M₀ ∧
      M.toSubmodule = M₀.toSubmodule.map (π m) ∧
      M₀.toSubmodule ≤ (F.R j).range ∧ M₀.toSubmodule ≤ (F.D j).space := by
  have nk := move.1
  rw [F.same,F.same] at nk
  have c := conjugate_action (π := π) m⁻¹ nk
  refine ⟨c.shift M,c.atom simple,?_,?_,?_⟩
  · change M.toSubmodule = (M.toSubmodule.map (π m⁻¹)).map (π m)
    apply le_antisymm
    · intro v hv
      exact ⟨π m⁻¹ v,⟨v,hv,rfl⟩,by rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,
        Module.End.one_apply]⟩
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu⟩ := in_old hv
    exact ⟨_,(old u).symm.trans (congrArg (π m⁻¹) hu)⟩
  exact Submodule.map_le_iff_le_comap.mpr (pure.trans ((F.D i).translate (F.D j) move))

end Layer
end CuspidalInduction
