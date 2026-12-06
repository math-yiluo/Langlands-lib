import Langlands.Representation.AlgebraicCompactAverage
import Mathlib.MeasureTheory.Integral.Prod

/-! # Scalar integration detected by compact averages -/

noncomputable section

namespace Langlands.HarmonicAnalysis.SmoothWeakIntegral

open MeasureTheory MeasureTheory.Measure
open Langlands.Representation.AlgebraicCompact

variable {K X V : Type*}
  [Group K] [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace X] [AddCommGroup V] [Module ℂ V]
  (ρ : _root_.Representation ℂ K V) (hρ : HasFiniteContinuousOrbits ρ)
  (ν : Measure K) [IsProbabilityMeasure ν]
  (μ : Measure X) [SFinite μ]

private theorem integrable_average_test
    (a : K → X ≃ᵐ X) (ha : ∀ k, MeasurePreserving (a k) μ μ)
    {f : X → V} (hf : ∀ k x, f (a k x) = ρ k (f x))
    (l : Module.Dual ℂ V)
    (hm : Measurable (fun z : K × X => l (f (a z.1 z.2))))
    (hl : Integrable (fun x => l (f x)) μ) :
    Integrable (fun x => l (average ρ hρ ν (f x))) μ ∧
      (∫ x, l (average ρ hρ ν (f x)) ∂μ) = ∫ x, l (f x) ∂μ := by
  let g (z : K × X) := l (f (a z.1 z.2))
  have hg : Integrable g (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun k => (ha k).integrable_comp_of_integrable hl
    · have hnorm (k : K) : (∫ x, ‖g (k, x)‖ ∂μ) = ∫ x, ‖l (f x)‖ ∂μ :=
        (ha k).integral_comp' (fun x => ‖l (f x)‖)
      exact (integrable_const (μ := ν) (∫ x, ‖l (f x)‖ ∂μ)).congr
        (Filter.Eventually.of_forall fun k => (hnorm k).symm)
  have havg (x : X) : l (average ρ hρ ν (f x)) = ∫ k, g (k, x) ∂ν := by
    rw [dual_average]
    simp only [g, hf]
  refine ⟨by simpa only [havg] using hg.integral_prod_right, ?_⟩
  calc
    (∫ x, l (average ρ hρ ν (f x)) ∂μ) = ∫ x, ∫ k, g (k, x) ∂ν ∂μ := by
      simp only [havg]
    _ = ∫ z, g z ∂ν.prod μ := (integral_prod_symm g hg).symm
    _ = ∫ k, ∫ x, g (k, x) ∂μ ∂ν := integral_prod g hg
    _ = ∫ x, l (f x) ∂μ := by
      have hslice (k : K) : (∫ x, g (k, x) ∂μ) = ∫ x, l (f x) ∂μ :=
        (ha k).integral_comp' (fun x => l (f x))
      simp only [hslice, integral_const, probReal_univ, one_smul]

variable [MeasurableMul K] [IsMulLeftInvariant ν]

include hρ ν in
/-- Integrals against tests separating a finite-dimensional fixed space determine
integrals against every invariant linear functional. The equivariance of the
integrand identifies the compact averages of the tests with averages over
measure-preserving changes of variable. -/
theorem integrate_of_separating_compact_tests [Module.Finite ℂ ρ.invariants]
    (a : K → X ≃ᵐ X) (ha : ∀ k, MeasurePreserving (a k) μ μ)
    {f : X → V} (hf : ∀ k x, f (a k x) = ρ k (f x))
    {w : V} (hw : w ∈ ρ.invariants)
    {ι : Type*} (l : ι → Module.Dual ℂ V)
    (hsep : ∀ y : ρ.invariants, (∀ i, l i y.val = 0) → y = 0)
    (hm : ∀ i, Measurable (fun z : K × X => l i (f (a z.1 z.2))))
    (hl : ∀ i, Integrable (fun x => l i (f x)) μ ∧
      (∫ x, l i (f x) ∂μ) = l i w)
    (φ : Module.Dual ℂ V) (hφ : ∀ k v, φ (ρ k v) = φ v) :
    Integrable (fun x => φ (f x)) μ ∧ (∫ x, φ (f x) ∂μ) = φ w := by
  let P := averageToInvariants ρ hρ ν
  let wK : ρ.invariants := ⟨w, hw⟩
  let A : Submodule ℂ (Module.Dual ℂ ρ.invariants) :=
    { carrier := {t | Integrable (fun x => t (P (f x))) μ ∧
        (∫ x, t (P (f x)) ∂μ) = t wK}
      zero_mem' := by simp
      add_mem' := by
        intro t u ht hu
        change Integrable (fun x => t (P (f x))) μ ∧ _ = _ at ht
        change Integrable (fun x => u (P (f x))) μ ∧ _ = _ at hu
        exact ⟨ht.1.add hu.1, (integral_add ht.1 hu.1).trans (congrArg₂ (· + ·) ht.2 hu.2)⟩
      smul_mem' := by
        intro c t ht
        change Integrable (fun x => t (P (f x))) μ ∧ _ = _ at ht
        exact ⟨ht.1.smul c, (integral_smul c _).trans (congrArg (c • ·) ht.2)⟩ }
  have htests (i : ι) : (l i).comp ρ.invariants.subtype ∈ A := by
    have h := integrable_average_test ρ hρ ν μ a ha hf (l i) (hm i) (hl i).1
    exact ⟨h.1, h.2.trans (hl i).2⟩
  have hA : A = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun y hy => ?_
    obtain ⟨z, rfl⟩ := (Module.evalEquiv ℂ ρ.invariants).surjective y
    have hz : z = 0 := hsep z fun i => (Submodule.mem_dualAnnihilator _).mp hy _ (htests i)
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  have hmem : φ.comp ρ.invariants.subtype ∈ A := hA.symm ▸ Submodule.mem_top
  have happly (x : V) : (φ.comp ρ.invariants.subtype) (P x) = φ x := by
    change φ (average ρ hρ ν x) = φ x
    rw [dual_average]
    simp only [hφ, integral_const, probReal_univ, one_smul]
  change Integrable (fun x => (φ.comp ρ.invariants.subtype) (P (f x))) μ ∧
    (∫ x, (φ.comp ρ.invariants.subtype) (P (f x)) ∂μ) = φ w at hmem
  simpa only [happly] using hmem

end Langlands.HarmonicAnalysis.SmoothWeakIntegral
