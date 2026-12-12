import Langlands.Representation.RealReductive.CompactTestOrbit
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The real compact-Casimir spectrum of a finite test orbit -/

noncomputable section

open Function Langlands.LinearLieGroup MeasureTheory
open scoped DirectSum ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

local notation "D" => R.smoothTestFunctions
local notation "C" => B.compactCasimirTestAction

/-- The compact Casimir restricted to a finite compact orbit span. -/
def compactCasimirOrbitAction (f : D) [FiniteDimensional ℂ (R.compactTestOrbitSpan f)] :
    Module.End ℂ (R.compactTestOrbitSpan f) :=
  (C).restrict fun _ hx => B.compactCasimirTestAction_mem_compactTestOrbitSpan hx

/-- Smooth test functions on which the compact Casimir acts by a specified real number. -/
def compactCasimirTestEigenspace (lam : ℝ) : Submodule ℂ D :=
  Module.End.eigenspace C (lam : ℂ)

theorem mem_compactCasimirTestEigenspace {lam : ℝ} {f : D} :
    f ∈ B.compactCasimirTestEigenspace lam ↔ C f = (lam : ℂ) • f :=
  Module.End.mem_eigenspace_iff

theorem compactCasimirTestEigenspace_iSupIndep :
    iSupIndep (B.compactCasimirTestEigenspace) :=
  (C).eigenspaces_iSupIndep.comp Complex.ofReal_injective

/-- The canonical sum map from real compact-Casimir eigenspaces as an equivalence
onto its range. -/
noncomputable def compactCasimirTestEigenspaceSumEquiv :
    (⨁ lam : ℝ, B.compactCasimirTestEigenspace lam) ≃ₗ[ℂ]
      (DirectSum.coeLinearMap B.compactCasimirTestEigenspace).range := by
  classical
  exact LinearEquiv.ofInjective _
    (B.compactCasimirTestEigenspace_iSupIndep.dfinsupp_lsum_injective)

variable [MeasurableSpace G] [BorelSpace G]

/-- The span of the compact translates of a bi-`K`-finite smooth test function
is a finite-dimensional sum of eigenspaces for the compact Casimir. -/
theorem exists_sum_compactCasimirTestEigenspace (μ : Measure G) [μ.Regular]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (f : D)
    (hf : (f : G → ℂ) ∈ R.biKFiniteTestFunctions) :
    ∃ (n : ℕ) (lam : Fin n → ℝ) (ψ : Fin n → D),
      (∀ i, ψ i ∈ R.compactTestOrbitSpan f ∧ ψ i ∈ B.compactCasimirTestEigenspace (lam i)) ∧
      f = ∑ i, ψ i := by
  let W := R.compactTestOrbitSpan f
  let : FiniteDimensional ℂ W := R.finiteDimensional_compactTestOrbitSpan f hf
  let j := R.smoothTestToL2 μ
  let ι := j.comp W.subtype
  let e : W ≃ₗ[ℂ] ι.range :=
    LinearEquiv.ofInjective ι ((R.smoothTestToL2_injective μ).comp Subtype.val_injective)
  let : FiniteDimensional ℂ ι.range := Module.Finite.equiv e
  let C₀ := B.compactCasimirOrbitAction f
  let C₁ := e.conj C₀
  have hC (v : W) : C₁ (e v) = e (C₀ v) := by
    rw [show C₁ = e.conj C₀ from rfl, LinearEquiv.conj_apply_apply,
      LinearEquiv.symm_apply_apply]
  have hsym : C₁.IsSymmetric := by
    intro x y
    obtain ⟨v, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [hC, hC]
    exact B.inner_compactCasimirTestAction μ (v : D) (w : D)
  let n := Module.finrank ℂ ι.range
  let b := hsym.eigenvectorBasis (n := n) rfl
  let lam := hsym.eigenvalues (n := n) rfl
  let v : W := ⟨f, R.mem_compactTestOrbitSpan f⟩
  let ψ (i : Fin n) : W := b.repr (e v) i • e.symm (b i)
  refine ⟨n, lam, fun i => (ψ i : D), fun i => ⟨(ψ i).2, ?_⟩, ?_⟩
  · have hb : C₀ (e.symm (b i)) = (lam i : ℂ) • e.symm (b i) := by
      apply e.injective
      have hsm : e ((lam i : ℂ) • e.symm (b i)) = (lam i : ℂ) • e (e.symm (b i)) :=
        e.toLinearMap.map_smul (lam i : ℂ) (e.symm (b i))
      rw [← hC, hsm, LinearEquiv.apply_symm_apply]
      exact hsym.apply_eigenvectorBasis rfl i
    rw [B.mem_compactCasimirTestEigenspace]
    have hψ : C₀ (ψ i) = (lam i : ℂ) • ψ i := by
      simp only [ψ, map_smul, hb]
      apply smul_comm
    exact congrArg (fun x : W => (x : D)) hψ
  · have h := congrArg (W.subtype.comp e.symm.toLinearMap) (b.sum_repr (e v))
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.subtype_apply] at h
    exact h.symm

theorem mem_range_compactCasimirTestEigenspaceSum (μ : Measure G) [μ.Regular]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] (f : D)
    (hf : (f : G → ℂ) ∈ R.biKFiniteTestFunctions) :
    f ∈ (DirectSum.coeLinearMap B.compactCasimirTestEigenspace).range := by
  classical
  obtain ⟨n, lam, ψ, hψ, he⟩ := B.exists_sum_compactCasimirTestEigenspace μ f hf
  rw [DirectSum.range_coeLinearMap, he]
  exact Submodule.sum_mem _ fun i _ =>
    (le_iSup B.compactCasimirTestEigenspace (lam i)) (hψ i).2

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
