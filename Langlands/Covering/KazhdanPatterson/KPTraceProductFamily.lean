import Langlands.Covering.KazhdanPatterson.KPTraceRemoveSection
import Langlands.Covering.KazhdanPatterson.KPTraceRadialPowers

/-! # Product comparisons with fixed and regular coordinates -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson.KPTracePlace
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula Langlands.Global Langlands.Automorphic
open ArchimedeanGL
variable {r n : ℕ} [NeZero n] {c : ℤ} {V W : Type} [Fintype V] [Fintype W]
  (P : V → KPTracePlace r n c) (L : ∀ v, (P v).Test → ℂ) (Q : V → Prop)
  (y : ∀ v, (P v).Test) (k : V)

/-- Fixed tests on `Q`, matches elsewhere, and regular support at `k`. -/
def ProductTests (x : ∀ v, (P v).Test) : Prop :=
  (∀ v, Q v → x v = y v) ∧ (∀ v, ¬Q v → (P v).Matches (x v)) ∧ (P k).RegularMatch (x k)

/-- All local factors enter symmetrically in the trace products. -/
def ProductComparison : Prop :=
  ∃ (I : Type) (m : I → ℕ) (a : I → ∀ v, (P v).Term), ∀ x, ProductTests P Q y k x →
    HasSum (fun i => (m i : ℂ) * ∏ v, (P v).cover (a i v) (x v)) (∏ v, L v (x v))

namespace ProductComparison

theorem reindex (e : W ≃ V) (i : W) (h : ProductComparison P L Q y (e i)) :
    ProductComparison (fun w => P (e w)) (fun w => L (e w)) (fun w => Q (e w)) (fun w => y (e w)) i := by
  obtain ⟨I,m,a,h⟩ := h
  refine ⟨I,m,fun j w => a j (e w),fun x hx => ?_⟩
  let x' := Equiv.piCongrLeft (fun v => (P v).Test) e x
  have he (w : W) : x' (e w) = x w := Equiv.piCongrLeft_apply_apply _ _ _ w
  have hx' : ProductTests P Q y (e i) x' := by
    refine ⟨?_,?_,by rw [he]; exact hx.2.2⟩
    · intro v hv
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [he]
      exact hx.1 w hv
    · intro v hv
      obtain ⟨w,rfl⟩ := e.surjective v
      rw [he]
      exact hx.2.1 w hv
  have h' := h x' hx'
  rw [← Equiv.prod_comp e (fun v => L v (x' v))] at h'
  simp_rw [he] at h'
  apply h'.congr_fun
  intro j
  rw [← Equiv.prod_comp e (fun v => (P v).cover (a j v) (x' v))]
  simp only [he]

/-- A single simple ordinary spectral value gives simultaneous integer multiplicities. -/
theorem of_powers {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {S : KPLinearIndex K r} {g : ℕ → SmoothCompactKernel K (r+1)} {a : ℝ}
    (hg : KPTraceLinearPowers S g a)
    (hs : KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S) (kpLinearInfiniteOperator S (g 1)))
    {I : Type} (d : I → ∀ v, (P v).Term) {R : ℝ} {u : I → ℕ → ℂ} {m : I → ℂ → ℕ}
    (hu : ∀ i, KPTracePowerValues R (u i) (m i))
    (h : ∀ x, ProductTests P Q y k x → ∀ j : ℕ,
      HasSum (fun i => (a : ℂ) * ((∏ v, (P v).cover (d i v) (x v)) * u i j))
        ((∏ v, L v (x v)) * operatorTrace (kpLinearInfiniteOperator S (g (2*j+1))))) :
    ProductComparison P L Q y k := by
  let X := {x // ProductTests P Q y k x}
  obtain ⟨z,_,hz⟩ := kpTraceSimplePowers (S := S) (g := g) (a := a) hg hs hu
    (fun x : X => ∏ v, L v (x.val v))
    (fun x : X => fun i => ∏ v, (P v).cover (d i v) (x.val v)) a (fun x => h _ x.property)
  refine ⟨I,fun i => m i z,d,fun x hx => ?_⟩
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.1.1.ne'
  simpa only [div_self ha,one_mul] using hz ⟨x,hx⟩

section Split
local notation "J" => Option (Bool ⊕ V)
variable (A : Option (Bool ⊕ V) → KPTracePlace r n c) (B : ∀ i, (A i).Test → ℂ)
  (q : Option (Bool ⊕ V) → Prop) (b : ∀ i, (A i).Test)
  (s : ∀ i : V, (A (some (.inr i))).TwistedModel) (t : ∀ j : Bool, (A (some (.inl j))).TwistedModel)

theorem separate (hq₀ : ¬ q none) (hq₁ : ∀ j, q (some (.inl j))) (hq₂ : ∀ i, ¬ q (some (.inr i)))
    (hs : ∀ i x, B (some (.inr i)) x = (A (some (.inr i))).twistedLinear (s i) x)
    (ht : ∀ j x, B (some (.inl j)) x = (A (some (.inl j))).twistedLinear (t j) x)
    (h : ProductComparison A B q b none) :
    RegularTestComparison (fun i => A (some (.inr i))) (fun j => A (some (.inl j))) s t
      (fun j => b (some (.inl j))) (A none) (B none) := by
  obtain ⟨I,m,d,h⟩ := h
  refine ⟨I,m,fun i j => d i (some (.inl j)),fun i v => d i (some (.inr v)),fun i => d i none,?_⟩
  intro x hx f hf
  let z : ∀ i : J, (A i).Test
    | none => f
    | some (.inl j) => b (some (.inl j))
    | some (.inr v) => x v
  have hz : ProductTests A q b none z := by
    refine ⟨?_,?_,hf⟩
    · rintro (_ | (j | v)) h'
      · exact (hq₀ h').elim
      · rfl
      · exact (hq₂ v h').elim
    · rintro (_ | (j | v)) h'
      · exact hf.1
      · exact (h' (hq₁ j)).elim
      · exact hx v
  have H := h z hz
  simp only [Fintype.prod_option,Fintype.prod_sum_type,ht,hs,z] at H
  rw [KPTracePlace.auxiliaryWeight, mul_comm _ (B none f)]
  refine H.congr_fun fun i => ?_
  rw [KPTracePlace.auxiliaryWeight]
  ac_rfl
end Split
end ProductComparison
#check ProductTests
#check ProductComparison
end Langlands.KazhdanPatterson.KPTracePlace
