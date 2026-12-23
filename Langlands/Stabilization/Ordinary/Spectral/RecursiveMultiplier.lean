import Langlands.Stabilization.Ordinary.Spectral.AdelicMultiplier
import Langlands.Stabilization.Ordinary.Spectral.RecursiveSlice

/-! # The infinitesimal scalar law through recursive endoscopic subtraction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

open Filter
open scoped Classical NNReal Topology
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) {Λ : Type z}

/-- Compatible realizations of the same scalar through proper transfers.
At every link the two auxiliary tests may be any lifts of the transferred
classes on which the scalar law can be realized. -/
inductive Lifted (b : Λ → ℂ) : ∀ i, (P.Ω i → Λ) → ℝ →
    (A.site i).Test → (A.site i).Test → Prop where
  | mk {i : ι} {p : P.Ω i → Λ} {t : ℝ} {x y : (A.site i).Test}
      (act : Realizes t (fun π => b (label (fun j => p ∘ P.coord i j) π)) x y)
      (lower : ∀ ω, P.SliceNull i p ω t)
      (f g : ∀ c, (A.site (A.next i c)).Test)
      (hx : ∀ c, (A.link i c).levels.kernel.mkQ (f c) = (A.link i c).valid.transferMap x)
      (hy : ∀ c, (A.link i c).levels.kernel.mkQ (g c) = (A.link i c).valid.transferMap y)
      (child : ∀ c, Lifted b (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) (f c) (g c)) :
      Lifted b i p t x y

variable {P} {i : ι} {p : P.Ω i → Λ} {t : ℝ} {x y : (A.site i).Test} {b : Λ → ℂ}

/-- It suffices to have a class of parameters closed under pullback and
one-step compatibility of the operators with transfer in the quotient. -/
theorem lifted_of_commute
    (allowed : ∀ j, (P.Ω j → Λ) → Prop)
    (op : ∀ j, (P.Ω j → Λ) → Operators (A.site j).data)
    (hp : allowed i p)
    (hpush : ∀ j q, allowed j q → ∀ c, allowed (A.next j c) (q ∘ P.push j c))
    (hs : ∀ j q, allowed j q → ∀ s, ScalarLaw (op j q) s
      (fun π => b (label (fun d => q ∘ P.coord j d) π)))
    (hn : ∀ j q, allowed j q → ∀ ω s, P.SliceNull j q ω s)
    (ht : ∀ j q, allowed j q → ∀ c (a : (A.site j).Test),
      (A.link j c).levels.kernel.mkQ (action (op (A.next j c) (q ∘ P.push j c))
        ((A.link j c).valid.representative a)) =
      (A.link j c).valid.transferMap (action (op j q) a)) :
    P.Lifted b i p t x (action (op i p) x) := by
  induction i using (measure A.rank).wf.induction generalizing t with
  | h i ih =>
    refine .mk (realizes_action _ (hs i p hp t) x) (fun ω => hn i p hp ω t)
      (fun c => (A.link i c).valid.representative x)
      (fun c => action (op (A.next i c) (p ∘ P.push i c)) ((A.link i c).valid.representative x))
      (fun c => (A.link i c).valid.project_representative x) (fun c => ht i p hp c x) ?_
    intro c
    apply ih (A.next i c) (A.decrease i c)
    exact hpush i p hp c

/-- A lower slice takes the same value on every representative of a
transferred class. -/
theorem SliceNull.congr (ω : Λ) (h : P.SliceNull i p ω t) (c : ProperClass (A.site i).S)
    {f : (A.site (A.next i c)).Test}
    (hf : (A.link i c).levels.kernel.mkQ f = (A.link i c).valid.transferMap x) :
    P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)
      ((A.link i c).valid.representative x) =
    P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift) f :=
  congrArg ((A.link i c).levels.kernel.liftQ _ (h c))
    (((A.link i c).valid.project_representative x).trans hf.symm)

theorem Lifted.trace_eq (h : P.Lifted b i p t x y) (ω : Λ) :
    P.traceSlice i p ω t y = b ω * P.traceSlice i p ω t x := by
  cases h with
  | mk act =>
    exact act.slice_eq (A.site i).level ((A.site i).estimated t) (fun j => p ∘ P.coord i j)
      (b := b) ω

/-- Descent with the parameter map composed at each step. The coefficient
for a fixed label factors through the sum over all proper classes. -/
theorem Lifted.residual_eq (h : P.Lifted b i p t x y) (ω : Λ) :
    P.residualSlice i p ω t y = b ω * P.residualSlice i p ω t x := by
  induction h with
  | @mk i p t x y act lower f g hx hy child ih =>
    rw [P.residualSlice_eq, LinearMap.sub_apply, LinearMap.sub_apply, mul_sub]
    have ha : P.traceSlice i p ω t y = b ω * P.traceSlice i p ω t x :=
      act.slice_eq (A.site i).level ((A.site i).estimated t) (fun j => p ∘ P.coord i j)
        (b := b) ω
    rw [ha]
    congr 1
    let s : A.ChildForms i := fun c =>
      P.residualSlice (A.next i c) (p ∘ P.push i c) ω (t + (A.link i c).shift)
    change (∑' c, A.term i s y c) = b ω * ∑' c, A.term i s x c
    rw [← tsum_mul_left]
    apply tsum_congr
    intro c
    unfold term s
    rw [SliceNull.congr ω (lower ω) c (hy c), SliceNull.congr ω (lower ω) c (hx c), ih c]
    exact mul_left_comm _ _ _

theorem Lifted.proper_eq (h : P.Lifted b i p t x y) (ω : Λ) :
    P.properSlice i p ω t y = b ω * P.properSlice i p ω t x := by
  have hr := h.residual_eq ω
  rw [P.residualSlice_eq, LinearMap.sub_apply, LinearMap.sub_apply, mul_sub, h.trace_eq ω] at hr
  exact sub_right_inj.mp hr

theorem Lifted.endoscopic_eq (h : P.Lifted b i p t x y) (ω : Λ) :
    P.endoscopicSlice i p ω t y = b ω * P.endoscopicSlice i p ω t x := by
  by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  · rw [P.endoscopicSlice_quasi i hq, h.trace_eq ω]
  · rw [endoscopicSlice, ite_eq_right hq, add_zero, h.proper_eq ω]

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ Λ) {r k : ℝ} {ω : Λ} {hω : ∀ v, (Z.z ω v).re ≤ r * ‖v‖}
  (B : Selection (Z.point ω r hω) k)

theorem residual_limit (u : ℕ → (A.site i).Test)
    (hb : ∀ κ, P.residualSlice i p κ t x ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hu : ∀ n, 0 < n → P.Lifted (fun κ => laplace (B.power n) (Z.z κ)) i p t x (u n)) :
    Tendsto (fun n => A.residual i t (u n)) atTop (𝓝 (P.residualSlice i p ω t x)) := by
  refine limit_of_slices Z B _ (P.hasSum_residualSlice i p t x).summable hb _ ?_
  intro n hn
  exact (P.hasSum_residualSlice i p t (u n)).congr_fun fun κ => ((hu n hn).residual_eq κ).symm

/-- The bound is needed only on nonzero *differences* at the original test. -/
theorem difference_limit (u : ℕ → (A.site i).Test)
    (hb : ∀ κ, P.endoscopicSlice i p κ t x - P.traceSlice i p κ t x ≠ 0 →
      ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hu : ∀ n, 0 < n → P.Lifted (fun κ => laplace (B.power n) (Z.z κ)) i p t x (u n)) :
    Tendsto (fun n => A.endoscopic i t (u n) - (A.site i).ordinary t (u n)) atTop
      (𝓝 (P.endoscopicSlice i p ω t x - P.traceSlice i p ω t x)) := by
  refine limit_of_slices Z B _
    ((P.hasSum_endoscopicSlice i p t x).sub (P.hasSum_traceSlice i p t x)).summable hb _ ?_
  intro n hn
  refine ((P.hasSum_endoscopicSlice i p t (u n)).sub (P.hasSum_traceSlice i p t (u n))).congr_fun ?_
  intro κ
  simp only [(hu n hn).endoscopic_eq, (hu n hn).trace_eq, mul_sub]

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
