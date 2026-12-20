import Langlands.Representation.Unitary.TemperedComponentGNS
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Extending an action from a dense space of sections -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace Langlands.Analysis
open Langlands.Archimedean

variable {G V H : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : G →* Module.End ℂ V) (L : V →ₗ[ℂ] H) (hd : DenseRange L)
  (hn : ∀ (g : G) (v : V), ‖L (ρ g v)‖ = ‖L v‖)

/-- Extension through the dense map `L`. The seminorm on sections may have a kernel. -/
def sectionAction : G →* H →L[ℂ] H where
  toFun g := ((L.comp (ρ g)).extendOfIsometry hd (hn g)).toContinuousLinearMap
  map_one' := by
    ext x
    refine hd.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
    rintro y ⟨v, rfl⟩
    change (L.comp (ρ 1)).extendOfIsometry hd (hn 1) (L v) = L v
    rw [LinearMap.extendOfIsometry_eq, LinearMap.comp_apply, map_one, Module.End.one_apply]
  map_mul' g h := by
    ext x
    refine hd.induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
    rintro y ⟨v, rfl⟩
    change (L.comp (ρ (g * h))).extendOfIsometry hd (hn (g * h)) (L v) =
      (L.comp (ρ g)).extendOfIsometry hd (hn g)
        ((L.comp (ρ h)).extendOfIsometry hd (hn h) (L v))
    simp only [LinearMap.extendOfIsometry_eq, LinearMap.comp_apply, map_mul, Module.End.mul_apply]

@[simp] theorem sectionAction_apply (g : G) (v : V) :
    sectionAction ρ L hd hn g (L v) = L (ρ g v) :=
  (L.comp (ρ g)).extendOfIsometry_eq hd (hn g) v

theorem sectionAction_inner (g : G) (x y : H) :
    ⟪sectionAction ρ L hd hn g x, sectionAction ρ L hd hn g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ((L.comp (ρ g)).extendOfIsometry hd (hn g)).inner_map_map x y

/-- Continuity need only be checked on the original sections. -/
theorem sectionAction_continuous [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hc : ∀ v : V, Continuous fun g => L (ρ g v)) :
    IsContinuousRepresentation (sectionAction ρ L hd hn) := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  refine TemperedComponent.isContinuousRepresentation_of_dense _ (fun g => ?_)
    (Set.range L) (hd.mono Submodule.subset_span) ?_
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (((L.comp (ρ g)).extendOfIsometry hd (hn g)).norm_map x).le
  · rintro _ ⟨v,rfl⟩
    simp only [sectionAction_apply]
    exact hc v

end Langlands.Analysis
