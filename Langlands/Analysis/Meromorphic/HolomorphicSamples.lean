import Langlands.Analysis.Meromorphic.LocalScalarization
import Langlands.Analysis.Meromorphic.ManifoldIdentity
import Langlands.Analysis.SeveralComplex.HolomorphicRows

/-! Holomorphic evaluation matrices from a system of finite type. -/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Langlands.Analysis.Meromorphic

open SeveralComplex

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- A converging sequence of parameters presents the values of the vectors under
every sequence of continuous linear tests by finite holomorphic evaluations. -/
def HasHolomorphicSamples (f : ℕ → V) : Prop :=
  ∃ (s : ℕ) (U : Set (Fin s → ℂ)) (_ : IsOpen U) (p : U) (z : ℕ → U),
    Tendsto z atTop (𝓝 p) ∧ ∀ ψ : ℕ → V →L[ℂ] ℂ,
      HasHolomorphicRows z (fun n j => ψ j (f n))

variable {s : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin s → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin s → ℂ) 1 M]

private theorem chart_representative {W : Set M} (p : M) {g : M → ℂ}
    (hg : MDifferentiableOn 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, ℂ) g W) :
    let e := chartAt (Fin s → ℂ) p
    let U := e.target ∩ e.symm ⁻¹' W
    ∃ h : holomorphicFunctions U, ∀ z : U, h.val z = g (e.symm z.val) := by
  intro e U
  have hd := differentiableOn_comp_chartAt_symm p hg
  let h : C(U, ℂ) := ⟨fun x => g (e.symm x.val), hd.continuousOn.restrict⟩
  refine ⟨⟨h, ?_⟩, fun _ => rfl⟩
  change DifferentiableOn ℂ (extendZero h) U
  exact hd.congr fun _ hx => extendZero_of_mem h hx

/-- A sequence in the fibers of a finite-type family over points converging to an
interior point has holomorphic samples after discarding a finite initial segment. -/
theorem IsFiniteTypeOn.hasHolomorphicSamples {A : M → Set V} {W : Set M}
    (hA : IsFiniteTypeOn 𝓘(ℂ, Fin s → ℂ) A W) (hW : IsOpen W)
    {p : M} (hp : p ∈ W) {x : ℕ → M} (hx : Tendsto x atTop (𝓝 p))
    {f : ℕ → V} (hf : ∀ᶠ n in atTop, f n ∈ A (x n)) :
    ∃ N : ℕ, HasHolomorphicSamples (fun n => f (n + N)) := by
  obtain ⟨r, B, hB, _, hspan⟩ := hA
  let e := chartAt (Fin s → ℂ) p
  let U := e.target ∩ e.symm ⁻¹' W
  have hU : IsOpen U := isOpen_chartAt_target_inter p hW
  have hps : p ∈ e.source := mem_chart_source _ _
  have him {y : M} (hy : y ∈ e.source ∩ W) : e y ∈ U := by
    refine ⟨e.map_source hy.1, ?_⟩
    rw [mem_preimage, e.left_inv hy.1]
    exact hy.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx.eventually
    ((e.open_source.inter hW).eventually_mem ⟨hps, hp⟩)).and hf)
  have ht (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  let z : ℕ → U := fun n => ⟨e (x (n + N)), him (ht n).1⟩
  refine ⟨N, s, U, hU, ⟨e p, him ⟨hps, hp⟩⟩, z, tendsto_subtype_rng.mpr ?_, ?_⟩
  · exact (e.continuousAt hps).tendsto.comp (hx.comp (tendsto_add_atTop_nat N))
  intro ψ
  choose u hu using fun n => hspan (x (n + N)) (ht n).1.2 (ht n).2
  choose g hg using fun j (k : Fin r) => chart_representative p (hB (Pi.single k 1) (ψ j))
  let c : ℕ → (Fin r → ℂ) →ₗ[ℂ] ℂ := fun n => {
    toFun := fun a => ∑ k, u n k * a k
    map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun a b => by simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨Fin r, inferInstance, c, g, ?_⟩
  intro n j
  change ψ j (f (n + N)) = ∑ k, u n k * (g j k).val (z n)
  rw [← hu n, clm_apply_eq_sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg j k (z n)]
  have he : (chartAt (Fin s → ℂ) p).symm (z n).val = x (n + N) := e.left_inv (ht n).1.1
  rw [he]

end Langlands.Analysis.Meromorphic
