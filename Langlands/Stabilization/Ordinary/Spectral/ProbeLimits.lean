import Langlands.Stabilization.Ordinary.Spectral.SliceLimits
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalProof

/-! Passing a comparison between an orbital tensor and a finite row of integrals to local limits. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4900

open MeasureTheory Function Filter
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped Classical Topology CompactlySupported TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral.SliceLimits

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {M : W → Type*} [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
    (e : W ≃ V) (q : ⨂[ℂ] w, M w)

private theorem evaluation_limit (l : ∀ w, ℕ → M w →ₗ[ℂ] ℂ) (a : ∀ w, M w →ₗ[ℂ] ℂ)
    (h : ∀ w x, Tendsto (fun n => l w n x) atTop (𝓝 (a w x))) :
    Tendsto (fun n => evaluate (fun w => l w n) q) atTop (𝓝 (evaluate a q)) := by
  induction q using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul,smul_eq_mul,evaluate_pure]
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun w _ => h w (x w))
  | add p r hp hr =>
    simp only [map_add]
    exact hp.add hr

variable {Y : V → Type*} [∀ v, MeasurableSpace (Y v)] [∀ v, TopologicalSpace (Y v)]
    [∀ v, T2Space (Y v)] [∀ v, SecondCountableTopology (Y v)] [∀ v, BorelSpace (Y v)]
    [∀ v, Nonempty (Y v)] (dy : ∀ v, Measure (Y v)) [∀ v, SigmaFinite (dy v)]
    [∀ v, IsFiniteMeasureOnCompacts (dy v)] (f : C_c(∀ v, Y v, ℂ))
    {I : Type*} [Fintype I] (d : I → ℂ)
    (l : ∀ w, ℕ → M w →ₗ[ℂ] ℂ) (u : I → ∀ v, ℕ → C(Y v, ℂ))

/-- Local probe indices can be chosen independently, even at places with equal limits. -/
def Matches : Prop := ∀ n : V → ℕ, evaluate (fun w => l w (n (e w))) q =
    ∑ i, d i * joint dy f (fun v => u i v (n v))

variable (a : ∀ w, M w →ₗ[ℂ] ℂ) (b : I → ∀ v, C(Y v, ℂ))

/-- Replace probes one place at a time. For each row entry the bound on the
moments may depend on the entry, place and joint test. -/
theorem compare (h : Matches e q dy f d l u)
    (hl : ∀ w x, Tendsto (fun n => l w n x) atTop (𝓝 (a w x)))
    (hu : ∀ i v, Approaches dy f v (u i v) (b i v)) :
    evaluate a q = ∑ i, d i * joint dy f (b i) := by
  let L (s : Finset V) (n : V → ℕ) (w : W) := if e w ∈ s then a w else l w (n (e w))
  let U (s : Finset V) (n : V → ℕ) (i : I) (v : V) := if v ∈ s then b i v else u i v (n v)
  have H (s : Finset V) : ∀ n, evaluate (L s n) q = ∑ i, d i * joint dy f (U s n i) := by
    induction s using Finset.induction_on with
    | empty => intro n; simpa [L,U] using h n
    | @insert v s hv ih =>
      intro n
      have ht : Tendsto (fun k : ℕ => evaluate (L s (update n v k)) q) atTop
          (𝓝 (evaluate (L (insert v s) n) q)) := by
        refine evaluation_limit q (fun w k => L s (update n v k) w) _ ?_
        intro w x
        by_cases he : e w = v
        · simpa [L, he, hv] using hl w x
        · simp only [L,update_of_ne he,Finset.mem_insert, he,false_or]
          exact tendsto_const_nhds
      apply tendsto_nhds_unique ht
      simp only [ih]
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
      have h1 (k : ℕ) : U s (update n v k) i = update (U s n i) v (u i v k) := by
        funext j
        by_cases hj : j = v
        · subst j; simp [U,hv]
        · simp [U,hj]
      have h2 : U (insert v s) n i = update (U s n i) v (b i v) := by
        funext j
        by_cases hj : j = v
        · subst j; simp [U]
        · simp [U,hj]
      simp only [h1,h2]
      exact tendsto_update dy f (U s n i) v _ _ (hu i v)
  simpa [L,U] using H Finset.univ (fun _ => 0)

end Langlands.Stabilization.Ordinary.Spectral.SliceLimits
