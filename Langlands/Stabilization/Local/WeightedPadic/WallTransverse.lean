import Langlands.Stabilization.Local.WeightedPadic.ChamberFactors
import Langlands.Stabilization.Local.WeightedPadic.PhaseDivision
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Nonvanishing on translates of a wall -/

noncomputable section
open Classical Polynomial Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic.Wall
open Spectral

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {e : E ≃ₗ[ℝ] A} {v : A} {S : Set (RealTorus Λ)} {f h : RealTorus Λ → ℂ}

/-- Translation by a real linear form vanishing on the normal. -/
def translate (e : E ≃ₗ[ℝ] A) (v : A) (s : RealTorus Λ) (l : Tangent v) : RealTorus Λ :=
  QuotientAddGroup.mk (l.val.toLinearMap.comp e.toLinearMap) + s

theorem phase_translate (x : Λ) (s : RealTorus Λ) (l : Tangent v) :
    phase x (translate e v s l) = frequency e v x l * phase x s := by
  rw [translate,phase_add,phase_mk]
  rfl

theorem phase_fixed {g : Λ} (hg : ∃ c : ℝ, e g.val = c • v) (s : RealTorus Λ) (l : Tangent v) :
    phase g (translate e v s l) = phase g s := by
  obtain ⟨c,hc⟩ := hg
  have hl : l.val v = 0 := l.prop
  rw [phase_translate, frequency, hc, map_smul, hl, smul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul]

/-- A continuous factor nonzero on `S` whose restriction to each translate is
analytic and not identically zero. -/
def TransverseFactor (e : E ≃ₗ[ℝ] A) (v : A) (S : Set (RealTorus Λ))
    (f : RealTorus Λ → ℂ) : Prop :=
  Continuous f ∧ (∀ s ∈ S, f s ≠ 0) ∧ ∀ s,
    AnalyticOnNhd ℝ (fun l => f (translate e v s l)) Set.univ ∧
    ∃ l, f (translate e v s l) ≠ 0

/-- A quotient on `S` of two transverse factors. -/
def Transverse (e : E ≃ₗ[ℝ] A) (v : A) (S : Set (RealTorus Λ))
    (f : RealTorus Λ → ℂ) : Prop :=
  ∃ p q, TransverseFactor e v S p ∧ TransverseFactor e v S q ∧ ∀ s ∈ S, p s = q s * f s

theorem TransverseFactor.const {c : ℂ} (hc : c ≠ 0) :
    TransverseFactor e v S (fun _ => c) :=
  ⟨continuous_const, fun _ _ => hc, fun _ => ⟨fun _ _ => analyticAt_const, 0, hc⟩⟩

theorem TransverseFactor.mul (hf : TransverseFactor e v S f) (hh : TransverseFactor e v S h) :
    TransverseFactor e v S (fun s => f s * h s) := by
  refine ⟨hf.1.mul hh.1, fun s hs => mul_ne_zero (hf.2.1 s hs) (hh.2.1 s hs), fun s => ?_⟩
  obtain ⟨af,l,hl⟩ := hf.2.2 s
  obtain ⟨ah,t,ht⟩ := hh.2.2 s
  refine ⟨fun x hx => (af x hx).mul (ah x hx), ?_⟩
  by_contra! hz
  have h0 : (fun x => h (translate e v s x)) = fun _ => 0 := by
    apply ah.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := l)
    filter_upwards [(af l trivial).continuousAt.eventually_ne hl] with x hx
    exact (mul_eq_zero.mp (hz x)).resolve_left hx
  exact ht (congrFun h0 t)

theorem Transverse.const {c : ℂ} (hc : c ≠ 0) (he : ∀ s ∈ S, f s = c) :
    Transverse e v S f :=
  ⟨_,_,.const hc,.const one_ne_zero,fun s hs => by rw [one_mul,he s hs]⟩

theorem Transverse.congr (hf : Transverse e v S f) (he : ∀ s ∈ S, f s = h s) :
    Transverse e v S h := by
  obtain ⟨p,q,hp,hq,heq⟩ := hf
  exact ⟨p,q,hp,hq,fun s hs => (heq s hs).trans (congrArg (q s * ·) (he s hs))⟩

theorem Transverse.mul (hf : Transverse e v S f) (hh : Transverse e v S h) :
    Transverse e v S (fun s => f s * h s) := by
  obtain ⟨p,q,hp,hq,he⟩ := hf
  obtain ⟨u,w,hu,hw,he'⟩ := hh
  exact ⟨_,_,hp.mul hu,hq.mul hw,fun s hs => by rw [he s hs,he' s hs]; ring⟩

theorem Transverse.inv (hf : Transverse e v S f) : Transverse e v S (fun s => (f s)⁻¹) := by
  obtain ⟨p,q,hp,hq,he⟩ := hf
  refine ⟨q,p,hq,hp,fun s hs => ?_⟩
  have hn := right_ne_zero_of_mul (show q s * f s ≠ 0 by rw [← he s hs]; exact hp.2.1 s hs)
  rw [he s hs,mul_inv_cancel_right₀ hn]

theorem phase_circle (x : Λ) (s : RealTorus Λ) : ‖phase x s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_exists {x : Λ} (hx : x ≠ 0) (z : Circle) : ∃ s : RealTorus Λ, phase x s = z := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℝ (show x.val ≠ 0 from fun hh => hx (Subtype.ext hh))
  refine ⟨QuotientAddGroup.mk ((t / f x.val) • f), ?_⟩
  rw [phase_mk,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf,Circle.coe_exp]

private theorem eval_analytic (u : Tangent v → ℂ) (l : Tangent v)
    (hu : AnalyticAt ℝ u l) (p : ℂ[X]) : AnalyticAt ℝ (fun t => p.eval (u t)) l := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact analyticAt_const.mul (hu.pow n)

variable [FiniteDimensional ℝ A]

private theorem transverse_eval (x : Λ) (p : ℂ[X]) (ds : Dense S)
    (hx : x = 0 ∨ e x.val ∉ Submodule.span ℝ {v}) (hp : ∀ s ∈ S, p.eval (phase x s) ≠ 0) :
    TransverseFactor e v S (fun s => p.eval (phase x s)) := by
  obtain ⟨a,ha⟩ := ds.nonempty
  refine ⟨p.continuous.comp (phase_continuous x),hp,fun s => ?_⟩
  simp_rw [phase_translate]
  refine ⟨fun l _ => eval_analytic _ l ((frequency_analytic e v x l).mul analyticAt_const) p,?_⟩
  rcases hx with rfl|hx
  · exact ⟨0, by simpa [frequency,phase] using hp a ha⟩
  obtain ⟨f,hf,hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hfv : f v = 0 := by
    have : f v ∈ (Submodule.span ℝ {v}).map f := ⟨v,Submodule.mem_span_singleton_self _,rfl⟩
    rwa [hv, Submodule.mem_bot] at this
  obtain ⟨t,ht⟩ := Circle.exp_surjective (⟨phase x a / phase x s,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_div,phase_circle,phase_circle,div_one])⟩ : Circle)
  let l : Tangent v := ⟨(t / f (e x.val)) • f.toContinuousLinearMap, by
    change (t / f (e x.val)) • f v = 0
    rw [hfv,smul_zero]⟩
  have hl : l.val (e x.val) = t := div_mul_cancel₀ _ hf
  have he : frequency e v x l = phase x a / phase x s := by
    rw [frequency,hl,← Circle.coe_exp,ht]
  have hn : phase x s ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_circle]; exact one_ne_zero)
  exact ⟨l,by rw [he,div_mul_cancel₀ _ hn]; exact hp a ha⟩

theorem transverse_phase {x : Λ} (ds : Dense S)
    (hx : x = 0 ∨ e x.val ∉ Submodule.span ℝ {v}) (hf : PhaseQuotient S x f) :
    Transverse e v S f := by
  obtain ⟨p,q,h⟩ := hf
  exact ⟨_,_,transverse_eval x p ds hx (fun s hs => (h s hs).1),
    transverse_eval x q ds hx (fun s hs => (h s hs).2.1),fun s hs => (h s hs).2.2⟩

end Langlands.Stabilization.Local.WeightedPadic.Wall
