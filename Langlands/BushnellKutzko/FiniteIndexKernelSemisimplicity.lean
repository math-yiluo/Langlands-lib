import Langlands.Representation.FiniteQuotientSemisimplicity
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.GroupTheory.Index
import Mathlib.Basic.Complex.Basic

/-! # Semisimplicity of complex representations trivial on a subgroup of finite index -/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation
open scoped MonoidAlgebra

universe uG uW

variable {Γ : Type uG} [Group Γ] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A trivial complex representation is semisimple: every subspace is invariant. -/
theorem isSemisimpleRepresentation_of_forall_eq_one (ρ : Representation ℂ Γ W)
    (h : ∀ g, ρ g = 1) : ρ.IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U.toSubmodule
  refine ⟨⟨C, fun g v hv => by simpa [h g] using hv⟩, ?_, ?_⟩
  · apply disjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hC.inf_eq_bot
  · apply codisjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hC.sup_eq_top

/-- A complex representation trivial on a subgroup of finite index is semisimple. -/
theorem isSemisimpleRepresentation_of_trivial_on_finiteIndex (ρ : Representation ℂ Γ W)
    (N : Subgroup Γ) [N.FiniteIndex] (h : ∀ n ∈ N, ρ n = 1) : ρ.IsSemisimpleRepresentation := by
  classical
  let N' := N.normalCore
  let : N'.Normal := inferInstanceAs N.normalCore.Normal
  let : N'.FiniteIndex := inferInstanceAs N.normalCore.FiniteIndex
  let : Fintype (Γ ⧸ N') := Subgroup.fintypeQuotientOfFiniteIndex
  let : Invertible (Fintype.card (Γ ⧸ N') : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact Langlands.FiniteQuotientAveraging.isSemisimpleRepresentation_of_normalRestriction ρ N'
    (isSemisimpleRepresentation_of_forall_eq_one _ fun n => h n (Subgroup.normalCore_le N n.2))

/-- The module form of `isSemisimpleRepresentation_of_trivial_on_finiteIndex`. -/
theorem isSemisimpleModule_of_trivial_on_finiteIndex (ρ : Representation ℂ Γ W)
    (N : Subgroup Γ) [N.FiniteIndex] (h : ∀ n ∈ N, ρ n = 1) :
    IsSemisimpleModule ℂ[Γ] ρ.asModule :=
  (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (isSemisimpleRepresentation_of_trivial_on_finiteIndex ρ N h)

/-- Coinduction from `P` of a representation trivial on `N ∩ P`-elements of a normal subgroup
`N ≤ P` of the ambient group is trivial on `N`. -/
theorem coind_eq_one_of_normal {P : Subgroup Γ} (σ : Representation ℂ P W) {N : Subgroup Γ}
    [N.Normal] (hN : ∀ n ∈ N, ∃ hn : n ∈ P, σ ⟨n, hn⟩ = 1) {n : Γ} (hn : n ∈ N) :
    coind P.subtype σ n = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change f.1 (x * n) = f.1 x
  obtain ⟨hP, hσ⟩ := hN (x * n * x⁻¹) (Subgroup.Normal.conj_mem inferInstance n hn x)
  have hf := f.2 ⟨x * n * x⁻¹, hP⟩ x
  have he : P.subtype ⟨x * n * x⁻¹, hP⟩ * x = x * n := by
    simp [mul_assoc]
  rw [he, hσ] at hf
  simpa using hf

end Langlands.BushnellKutzko
