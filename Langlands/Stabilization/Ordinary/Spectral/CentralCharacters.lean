import Langlands.Stabilization.Ordinary.Spectral.CuspidalHeights
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Central character separation in the local virtual character expansion -/

noncomputable section
set_option autoImplicit false

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz

namespace Langlands.Stabilization.Ordinary.Spectral

section Separation

variable {A Z : Type*} [AddCommGroup A] [Module ℂ A]
  (ρ : Z → Module.End ℂ A) (ω : Z → ℂ)

/-- Linear forms transforming by `ω` under the central translations `ρ`. -/
def centralSpace : Submodule ℂ (A →ₗ[ℂ] ℂ) :=
  ⨅ z, Module.End.eigenspace (ρ z).dualMap (ω z)

theorem mem_centralSpace {T : A →ₗ[ℂ] ℂ} :
    T ∈ centralSpace ρ ω ↔ ∀ z, T.comp (ρ z) = ω z • T := by
  simp only [centralSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  rfl

/-- Only virtual characters with the specified central character are needed.
No linear independence or finiteness of the full family is required. -/
theorem span_inf_centralSpace {S : Set (A →ₗ[ℂ] ℂ)}
    (hS : ∀ U ∈ S, ∃ μ, U ∈ centralSpace ρ μ) :
    Submodule.span ℂ S ⊓ centralSpace ρ ω =
      Submodule.span ℂ (S ∩ ↑(centralSpace ρ ω)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr fun U hU =>
    ⟨Submodule.subset_span hU.1, hU.2⟩)
  rintro T ⟨hT, hω⟩
  obtain ⟨s, hs, ht⟩ := Submodule.mem_span_finite_of_mem_span hT
  clear hT
  induction s using Finset.induction_on generalizing T with
  | empty =>
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at ht
    exact ht ▸ Submodule.zero_mem _
  | @insert U s _ ih =>
    rw [Finset.coe_insert] at hs ht
    obtain ⟨hu, hs⟩ := Set.insert_subset_iff.mp hs
    obtain ⟨μ, hμ⟩ := hS U hu
    obtain ⟨a, V, hV, rfl⟩ := Submodule.mem_span_insert.mp ht
    by_cases e : μ = ω
    · subst μ
      have hv := (centralSpace ρ ω).sub_mem hω ((centralSpace ρ ω).smul_mem a hμ)
      rw [add_sub_cancel_left] at hv
      exact Submodule.add_mem _ (Submodule.smul_mem _ a
        (Submodule.subset_span ⟨hu, hμ⟩)) (ih hv hs hV)
    · obtain ⟨z, hz⟩ := Function.ne_iff.mp e
      let L : Module.End ℂ (A →ₗ[ℂ] ℂ) := (ρ z).dualMap - μ z • LinearMap.id
      have eval (ν : Z → ℂ) (W : A →ₗ[ℂ] ℂ) (hw : W ∈ centralSpace ρ ν) :
          L W = (ν z - μ z) • W := by
        change W.comp (ρ z) - μ z • W = _
        rw [(mem_centralSpace ρ ν).mp hw z, sub_smul]
      have stable : Submodule.span ℂ (s : Set (A →ₗ[ℂ] ℂ)) ≤
          (Submodule.span ℂ (s : Set (A →ₗ[ℂ] ℂ))).comap L := by
        refine Submodule.span_le.mpr fun W hw => ?_
        obtain ⟨ν, hν⟩ := hS W (hs hw)
        change L W ∈ Submodule.span ℂ (s : Set (A →ₗ[ℂ] ℂ))
        rw [eval ν W hν]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
      have hkill : (ω z - μ z) • (a • U + V) = L V := by
        rw [← eval ω _ hω, map_add, map_smul, eval μ U hμ, sub_self, zero_smul,
          smul_zero, zero_add]
      apply (Submodule.smul_mem_iff _ (sub_ne_zero.mpr hz.symm)).mp
      apply ih ((centralSpace ρ ω).smul_mem _ hω) hs
      rw [hkill]
      exact stable hV

end Separation

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {ι : Type*} (O : OrbitalChart D ι)
  {Y : Type*} [TopologicalSpace Y] {p : ι → Y}
  (Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c)))
  {Z : Type*} (ρ : Z → Module.End ℂ O.compact.Q) (ω : Z → ℂ)

/-- Reduction to the tempered elliptic part modulo induced distributions.
For a properly induced term the constant term need only be described by
its evaluations on the smaller orbital quotient. -/
theorem mem_mod_induced_of_central
    {S ell temp : Set (O.compact.Q →ₗ[ℂ] ℂ)}
    (hS : ∀ U ∈ S, ∃ μ, U ∈ centralSpace ρ μ)
    (hsplit : ∀ U ∈ S, U ∈ ell ∨
      ∃ (A : Tests.{u,v}) (C : O.compact.Q →ₗ[ℂ] A.Q) (F : A.Q →ₗ[ℂ] ℂ),
        (∀ i, ∃ c, ∃ τ ∈ Ind c, τ.val = (A.eval i).comp C) ∧ U = F.comp C)
    (htemp : ∀ U ∈ ell, ∀ μ, U ∈ centralSpace ρ μ → (∀ z, ‖μ z‖ = 1) → U ∈ temp)
    (hunit : ∀ z, ‖ω z‖ = 1) {T : O.compact.Q →ₗ[ℂ] ℂ}
    (hω : T ∈ centralSpace ρ ω) (hT : T ∈ Submodule.span ℂ S) :
    T ∈ Submodule.span ℂ temp ⊔ (inducedKernel O Ind).dualAnnihilator := by
  have ht : T ∈ Submodule.span ℂ S ⊓ centralSpace ρ ω := ⟨hT, hω⟩
  rw [span_inf_centralSpace ρ ω hS] at ht
  refine Submodule.span_le.mpr ?_ ht
  rintro U ⟨hu, hw⟩
  rcases hsplit U hu with he | ⟨A, C, F, hc, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span (htemp U he ω hw hunit))
  · exact Submodule.mem_sup_right (comp_mem_annihilator O Ind C hc F)

end Langlands.Stabilization.Ordinary.Spectral
