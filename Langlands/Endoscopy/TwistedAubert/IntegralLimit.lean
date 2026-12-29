import Langlands.Representation.NormalizedIntertwining.CompactTestIntegration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Passing intertwining identities through cutoffs of weak integrals -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.CompactVariation
open Filter MeasureTheory _root_.Topology
universe u v w
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- Each truncated scalar integrand is either unchanged or zero, and each point
is eventually retained. No nesting of cutoffs is required. -/
theorem tendsto_cutoff_integral (f : X → ℂ) (g : ℕ → X → ℂ) (a : ℂ) (b : ℕ → ℂ)
    (hf : Integrable f μ) (ha : (∫ t, f t ∂μ) = a)
    (hg : ∀ n, AEStronglyMeasurable (g n) μ) (hb : ∀ n, (∫ t, g n t ∂μ) = b n)
    (hc : ∀ n t, g n t = f t ∨ g n t = 0)
    (he : ∀ t, ∀ᶠ n in atTop, g n t = f t) : Tendsto b atTop (𝓝 a) := by
  rw [← funext hb,← ha]
  refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖) hg hf.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun t => ?_
    rcases hc n t with ht | ht
    · exact le_of_eq (congrArg norm ht)
    · rw [ht,norm_zero]
      exact norm_nonneg _
  · exact ae_of_all _ fun t => tendsto_const_nhds.congr' ((he t).mono fun _ h => h.symm)

/-- Convergence against separating tests on a finite-dimensional subspace
implies convergence against every linear functional. -/
theorem tendsto_all_tests {ι : Type*} (l : ι → Module.Dual ℂ V)
    (hsep : ∀ x, (∀ i, l i x = 0) → x = 0) (A : Submodule ℂ V) [Module.Finite ℂ A]
    {v : ℕ → V} {x : V} (hv : ∀ n, v n ∈ A) (hx : x ∈ A)
    (hl : ∀ i, Tendsto (fun n => l i (v n)) atTop (𝓝 (l i x)))
    (φ : Module.Dual ℂ V) : Tendsto (fun n => φ (v n)) atTop (𝓝 (φ x)) := by
  let y : ℕ → A := fun n => ⟨v n,hv n⟩
  let a : A := ⟨x,hx⟩
  let D : Submodule ℂ (Module.Dual ℂ A) :=
    { carrier := {ψ | Tendsto (fun n => ψ (y n)) atTop (𝓝 (ψ a))}
      zero_mem' := tendsto_const_nhds
      add_mem' := fun hf hg => Filter.Tendsto.add hf hg
      smul_mem' := fun c _ hf => Filter.Tendsto.const_smul hf c }
  have hD : D = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    refine eq_bot_iff.mpr fun ξ hξ => ?_
    obtain ⟨z,rfl⟩ := (Module.evalEquiv ℂ A).surjective ξ
    have hz : z = 0 := by
      apply Subtype.ext
      exact hsep z fun i => (Submodule.mem_dualAnnihilator _).mp hξ
        ((l i).comp A.subtype) (hl i)
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  have hφ : φ.comp A.subtype ∈ D := hD.symm ▸ Submodule.mem_top
  exact hφ

/-- A fixed operator commutes with a weak limit at a common finite level.
Only the source sequence needs a finite-dimensional bound. -/
theorem map_of_test_limits {ι κ : Type*} (l : ι → Module.Dual ℂ V)
    (m : κ → Module.Dual ℂ W) (hsep : ∀ x, (∀ i, l i x = 0) → x = 0)
    (hsep' : ∀ x, (∀ i, m i x = 0) → x = 0) (A : Submodule ℂ V) [Module.Finite ℂ A]
    {v : ℕ → V} {x : V} (hv : ∀ n, v n ∈ A) (hx : x ∈ A) (T : V →ₗ[ℂ] W) (y : W)
    (hl : ∀ i, Tendsto (fun n => l i (v n)) atTop (𝓝 (l i x)))
    (hm : ∀ j, Tendsto (fun n => m j (T (v n))) atTop (𝓝 (m j y))) : T x = y := by
  apply sub_eq_zero.mp
  apply hsep'
  intro j
  rw [map_sub,sub_eq_zero]
  exact tendsto_nhds_unique (tendsto_all_tests l hsep A hv hx hl ((m j).comp T)) (hm j)

end Langlands.Endoscopy.TwistedAubert.CompactVariation
