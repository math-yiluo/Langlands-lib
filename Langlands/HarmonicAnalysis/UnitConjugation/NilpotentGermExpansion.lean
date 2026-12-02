import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermVanishing
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Germ expansion in a basis of nilpotent orbital distributions -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace Langlands.HarmonicAnalysis.UnitConjugation

open QuotientIntegration

variable (F A : Type*) [NontriviallyNormedField F] [CompleteSpace F] [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- There are finitely many nilpotent orbital distributions and tests dual to them. For each
additional test, its value on an invariant distribution with sufficiently small characteristic
coefficients is a sum of its nilpotent orbital values times that distribution's dual-test values. -/
def NilpotentGermExpansionStatement
    (F A : Type*) [NontriviallyNormedField F] [CompleteSpace F] [NormedRing A] [NormedAlgebra F A]
    [FiniteDimensional F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] : Prop :=
  ∃ (n : ℕ) (L : Fin n → Distribution A) (e : Fin n → SchwartzBruhat A),
    (∀ i, L i ∈ nilpotentOrbitals A) ∧
    (∀ i j, L j (e i) = if j = i then 1 else 0) ∧
    ∀ f : SchwartzBruhat A,
      ∃ V : Set (Fin (Module.finrank F A) → F), IsOpen V ∧ 0 ∈ V ∧
        ∀ D ∈ invariantSupportedIn (leftRegularCoefficients F ⁻¹' V),
          D f = ∑ i, L i f * D (e i)

private theorem span_nilpotentOrbitals_le :
    Submodule.span ℂ (nilpotentOrbitals A) ≤ invariantSupportedIn {x : A | IsNilpotent x} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, mQ, bQ, μG, hμG, μH, hμH, hright, ν, hν, hconv, rfl⟩
  exact invariantSupportedIn_mono
    (show ({x} : Set A) ⊆ {y : A | IsNilpotent y} from singleton_subset_iff.mpr hx)
    (orbitalDistribution_mem_invariantSupportedIn_of_isCompatible x μG μH ν hν hconv)

/-- Finite-dimensional nilpotent spanning implies the germ expansion, with one choice of basis
and dual tests for all test-dependent neighborhoods. -/
theorem nilpotentGermExpansion
    (hfin : FiniteDimensional ℂ (invariantSupportedIn {x : A | IsNilpotent x}))
    (hspan : invariantSupportedIn {x : A | IsNilpotent x} ≤
      Submodule.span ℂ (nilpotentOrbitals A)) : NilpotentGermExpansionStatement F A := by
  classical
  let W := Submodule.span ℂ (nilpotentOrbitals A)
  let : FiniteDimensional ℂ (invariantSupportedIn {x : A | IsNilpotent x}) := hfin
  let : FiniteDimensional ℂ W := Module.Finite.of_injective
    (Submodule.inclusion (span_nilpotentOrbitals_le A))
    (Submodule.inclusion_injective (span_nilpotentOrbitals_le A))
  obtain ⟨L, hL, hLspan, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (nilpotentOrbitals A)
  let U := Submodule.span ℂ (Set.range L)
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range L)
  let b := Module.Basis.span hind
  have hsurj : Function.Surjective U.subtype.flip :=
    LinearMap.flip_surjective_iff₁.mpr U.injective_subtype
  choose e he using fun i => hsurj (b.coord i)
  have hdual (i j) : L j (e i) = if j = i then 1 else 0 := by
    have h := DFunLike.congr_fun (he i) (b j)
    change (b j).val (e i) = b.coord i (b j) at h
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa only [b, Module.Basis.coe_span_apply] using h
  refine ⟨_, L, e, hL, hdual, ?_⟩
  intro f
  let g := f - ∑ i, L i f • e i
  let eval : Distribution A →ₗ[ℂ] ℂ := Module.Dual.eval ℂ (SchwartzBruhat A) g
  have hker : U ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L j g = 0
    simp [g, map_sum, hdual, smul_eq_mul, mul_ite]
  have hg (D : Distribution A) (hD : D ∈ nilpotentOrbitals A) : D g = 0 :=
    LinearMap.mem_ker.mp (hker (by rw [show U = W from hLspan]; exact Submodule.subset_span hD))
  obtain ⟨V, hV, hzero, hvanish⟩ :=
    exists_open_leftRegularCoefficients_vanishing_of_nilpotentOrbitals (F := F) hspan
      (fun _ : Unit => g) (fun D hD _ => hg D hD)
  refine ⟨V, hV, hzero, fun D hD => ?_⟩
  exact sub_eq_zero.mp (by simpa [g, map_sum, smul_eq_mul] using hvanish D hD ())

end Langlands.HarmonicAnalysis.UnitConjugation
