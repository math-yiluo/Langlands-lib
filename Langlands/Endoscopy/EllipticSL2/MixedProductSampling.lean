import Langlands.Endoscopy.EllipticSL2.MixedProductDetection

/-! # Finite sampling of mixed orbital expansions -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section Sampling

/-- Extract a basis of evaluation vectors. The same coefficients interpolate every
function in the span, including when some of the generators vanish. -/
theorem sample_span {X ι : Type*} [Fintype ι] (F : ι → X → ℂ) :
    ∃ n ≤ Fintype.card ι, ∃ (Y : Fin n → X) (L : X → Fin n →₀ ℂ),
      ∀ f ∈ Submodule.span ℂ (Set.range F), ∀ x, f x =
        Finsupp.linearCombination ℂ (f ∘ Y) (L x) := by
  classical
  let E : X → ι → ℂ := fun x i => F i x
  obtain ⟨B, hB, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range E)
  choose Y hY using hB
  have h (x : X) : E x ∈ Submodule.span ℂ (Set.range B) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self x)
  choose L hL using fun x => Finsupp.mem_span_range_iff_exists_finsupp.mp (h x)
  refine ⟨_, (Submodule.finrank_le _).trans (Module.finrank_pi ℂ).le, Y, L, ?_⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    intro x
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Function.comp_apply, ← hY, E] using (congrFun (hL x) i).symm
  | zero => intro x; simp
  | add f g _ _ hf hg =>
    intro x
    rw [Pi.add_apply, hf x, hg x]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, Pi.add_apply,
      smul_add, Finset.sum_add_distrib]
  | smul a f _ hf =>
    intro x
    rw [Pi.smul_apply, hf x]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem sum_mem_of_trace {X Y Z : Type*} (t : Y → Z) (V : X → Y → ℂ)
    (hf : ∀ x, Function.FactorsThrough (V x) t) (b : Y →₀ ℂ) (g : X → ℂ)
    (M : Submodule ℂ (X → ℂ))
    (h : ∀ k ∈ (b.mapDomain t).support, (fun x => Function.extend t (V x) 0 k * g x) ∈ M) :
    (fun x => Finsupp.linearCombination ℂ (V x) b * g x) ∈ M := by
  have he : (fun x => Finsupp.linearCombination ℂ (V x) b * g x) =
      Finsupp.linearCombination ℂ (fun k x => Function.extend t (V x) 0 k * g x)
        (b.mapDomain t) := by
    funext x
    have hv : Finsupp.linearCombination ℂ (Function.extend t (V x) 0) (b.mapDomain t) =
        Finsupp.linearCombination ℂ (V x) b := by
      rw [Finsupp.linearCombination_mapDomain, (hf x).extend_comp]
    rw [← hv]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Finset.sum_mul, smul_eq_mul, mul_assoc]
  rw [he, Finsupp.linearCombination_apply, Finsupp.sum]
  exact M.sum_mem fun k hk => M.smul_mem _ (h k hk)

end Sampling

variable {K : Type} [Field K] [NumberField K] {I J : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (U : Finset K) (V : Finset (Scalars S))

/-- Only the support after summing over equal traces has to be bounded. -/
def TraceSupport (b : Row d W →₀ ℂ) (p : J → (I → Bool) → LocalRow d W →₀ ℂ) : Prop :=
  (b.mapDomain halfTrace).support ⊆ U ∧
    ∀ j e, ((p j e).mapDomain finiteTrace).support ⊆ V

variable [Fintype I] [DecidableEq I] [Fintype J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  (N : Choices d S) (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)

omit [DecidableEq I] [Fintype J] in
def traceEntry (W : Set (Coordinates S)) : (U ⊕ J × (I → Bool) × V) → Source I S → ℂ
  | .inl k, y => Function.extend halfTrace (groupRows r N a t μ dt W y) 0 k.val
  | .inr (j, e, k), y =>
    Function.extend finiteTrace (fun w : LocalRow d W => finiteValue (finiteTransfer N y.2) w.val)
      0 k.val * ∏ i, (A j i (e i)).orbit (y.1 i)

theorem orbitalExpansion_mem {b : Row d W →₀ ℂ} {p : J → (I → Bool) → LocalRow d W →₀ ℂ}
    (h : TraceSupport U V b p) :
    orbitalExpansion r b N a t μ dt hz A p ∈
      Submodule.span ℂ (Set.range (traceEntry r U V N a t μ dt hz A W)) := by
  let M := Submodule.span ℂ (Set.range (traceEntry r U V N a t μ dt hz A W))
  have hr : (fun y => Finsupp.linearCombination ℂ (groupRows r N a t μ dt W y) b * 1) ∈ M := by
    apply sum_mem_of_trace halfTrace _ (groupRows_factorsThrough r N a t μ dt)
    intro k hk
    simp only [mul_one]
    exact Submodule.subset_span ⟨Sum.inl ⟨k, h.1 hk⟩, rfl⟩
  have hc (j : J) (e : I → Bool) :
      (fun y : Source I S => mass (p j e) (finiteTransfer N y.2) *
        ∏ i, (A j i (e i)).orbit (y.1 i)) ∈ M := by
    apply sum_mem_of_trace finiteTrace
      (fun (y : Source I S) (w : LocalRow d W) => finiteValue (finiteTransfer N y.2) w.val)
      (fun y => finiteTransfer_factorsThrough N y.2)
    intro k hk
    exact Submodule.subset_span ⟨Sum.inr (j, e, ⟨k, h.2 j e hk⟩), rfl⟩
  have H := M.add_mem hr (M.sum_mem (t := Finset.univ) fun j _ =>
    M.sum_mem (t := Finset.univ) fun e _ => hc j e)
  convert H using 1
  ext y
  simp only [orbitalExpansion, orbitalSum, Pi.add_apply, Finset.sum_apply, mul_one]

/-- One list of pure source tests interpolates every expansion with the stated trace bounds. -/
theorem exists_samples (W : Set (Coordinates S)) :
    ∃ n ≤ U.card + Fintype.card J * (2 ^ Fintype.card I * V.card),
      ∃ (Y : Fin n → Source I S) (L : Source I S → Fin n →₀ ℂ),
        ∀ (b : Row d W →₀ ℂ) p, TraceSupport U V b p → ∀ y,
          orbitalExpansion r b N a t μ dt hz A p y =
            Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p ∘ Y) (L y) := by
  obtain ⟨n, hn, Y, L, he⟩ := sample_span (traceEntry r U V N a t μ dt hz A W)
  refine ⟨n, ?_, Y, L, fun b p h => he _ (orbitalExpansion_mem r U V N a t μ dt hz A h)⟩
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using hn

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
