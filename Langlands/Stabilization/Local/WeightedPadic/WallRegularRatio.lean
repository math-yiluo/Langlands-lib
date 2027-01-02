import Langlands.Stabilization.Local.WeightedPadic.WallTransverse
import Langlands.Stabilization.Local.WeightedPadic.CircleSquareProof

/-! # Testing a rank-one quotient at a fixed normal phase -/

noncomputable section
open Classical Polynomial Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral TwistPolynomial Wall

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {e : E ≃ₗ[ℝ] A} {v : A} {S : Set (RealTorus Λ)} {f h : RealTorus Λ → ℂ} {g : Λ}

namespace TorusUnit

theorem of_expansion {p q : ComplexTwist Λ → ℂ} (hp : FiniteExpansion p) (hq : FiniteExpansion q)
    (hn : ∀ t, p (unitary t) ≠ 0 ∧ q (unitary t) ≠ 0)
    (he : ∀ s ∈ S, p (unitary s) = q (unitary s) * f s) : TorusUnit S f := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  simp_rw [ha,hb] at hn he
  exact ⟨a,b,hn,he⟩

theorem const {c : ℂ} (hc : c ≠ 0) (he : ∀ s ∈ S, f s = c) : TorusUnit S f :=
  of_expansion (.const c) (.const 1) (fun _ => ⟨hc,one_ne_zero⟩) (fun s hs => by rw [one_mul,he s hs])

theorem mul (hf : TorusUnit S f) (hh : TorusUnit S h) : TorusUnit S (fun s => f s * h s) := by
  obtain ⟨p,q,hn,he⟩ := hf
  obtain ⟨u,w,hm,hd⟩ := hh
  have expand (r : Λ →₀ ℂ) : FiniteExpansion (fun z => laurent r (twistValues z)) := ⟨r,fun _ => rfl⟩
  refine of_expansion ((expand p).smul (expand u)) ((expand q).smul (expand w))
    (fun t => ⟨mul_ne_zero (hn t).1 (hm t).1, mul_ne_zero (hn t).2 (hm t).2⟩) ?_
  intro s hs
  have ht : twistValues (unitary s) = fun x => phase x s := rfl
  simp only [ht,smul_eq_mul,he s hs,hd s hs]
  ring

theorem congr (hf : TorusUnit S f) (he : ∀ s ∈ S, f s = h s) : TorusUnit S h := by
  obtain ⟨p,q,hn,hd⟩ := hf
  exact ⟨p,q,hn,fun s hs => by rw [hd s hs,he s hs]⟩

theorem of_phase (g : Λ) (p q : ℂ[X])
    (hn : ∀ t, p.eval (phase g t) ≠ 0 ∧ q.eval (phase g t) ≠ 0)
    (he : ∀ s ∈ S, p.eval (phase g s) = q.eval (phase g s) * f s) : TorusUnit S f :=
  of_expansion (eval_finite g p) (eval_finite g q) hn he

end TorusUnit

namespace PhaseQuotient

theorem div (hf : PhaseQuotient S g f) (hh : PhaseQuotient S g h) :
    PhaseQuotient S g (fun s => f s / h s) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨u,w,hu⟩ := hh
  refine ⟨p * w,q * u,fun s hs => ?_⟩
  obtain ⟨pn,qn,pe⟩ := hp s hs
  obtain ⟨un,wn,ue⟩ := hu s hs
  have hn := right_ne_zero_of_mul (ue ▸ un : w.eval (phase g s) * h s ≠ 0)
  rw [eval_mul,eval_mul]
  refine ⟨mul_ne_zero pn wn,mul_ne_zero qn un,?_⟩
  rw [pe,ue]
  field_simp

private theorem reduced (hf : PhaseQuotient S g f) :
    ∃ p q : ℂ[X], (∀ s ∈ S, p.eval (phase g s) ≠ 0 ∧ q.eval (phase g s) ≠ 0 ∧
      p.eval (phase g s) = q.eval (phase g s) * f s) ∧
      ∀ z : ℂ, p.eval z = 0 → q.eval z ≠ 0 := by
  obtain ⟨p,q,h⟩ := hf
  by_cases hs : S.Nonempty
  · obtain ⟨a,ha⟩ := hs
    induction hn : q.natDegree using Nat.strong_induction_on generalizing p q with
    | h n ih =>
      by_cases he : ∀ z : ℂ, p.eval z = 0 → q.eval z ≠ 0
      · exact ⟨p,q,h,he⟩
      push Not at he
      obtain ⟨z,hz,hz'⟩ := he
      obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from hz)
      obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (show q.IsRoot z from hz')
      have hw0 : w ≠ 0 := by
        intro h0
        exact (h a ha).2.1 (by simp [hw,h0])
      have lt : w.natDegree < n := by
        rw [← hn,hw,natDegree_mul (X_sub_C_ne_zero _) hw0,natDegree_X_sub_C]
        omega
      refine ih _ lt u w (fun s hs => ?_) rfl
      obtain ⟨pn,qn,pe⟩ := h s hs
      rw [hu,eval_mul] at pn
      rw [hw,eval_mul] at qn
      rw [hu,hw,eval_mul,eval_mul,mul_assoc] at pe
      exact ⟨right_ne_zero_of_mul pn,right_ne_zero_of_mul qn,mul_left_cancel₀ (left_ne_zero_of_mul pn) pe⟩
  · exact ⟨1,1,fun s h => (hs ⟨s,h⟩).elim,by simp⟩

private theorem zero_unit (ds : Dense S) (hf : PhaseQuotient S 0 f) : TorusUnit S f := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨a,ha⟩ := ds.nonempty
  refine TorusUnit.of_phase 0 p q (fun t => ?_) (fun s hs => (h s hs).2.2)
  simpa [phase] using And.intro (h a ha).1 (h a ha).2.1

/-- A quotient in a normal phase that is also transverse has no zeros or poles
on the torus after cancellation. -/
theorem of_transverse (ds : Dense S) (hg : ∃ c : ℝ, e g.val = c • v)
    (hf : PhaseQuotient S g f) (ht : Transverse e v S f) : TorusUnit S f := by
  obtain ⟨p,q,hp,hr⟩ := hf.reduced
  obtain ⟨a,b,ha,hb,he⟩ := ht
  have eq : Set.EqOn (fun t => p.eval (phase g t) * b t) (fun t => q.eval (phase g t) * a t) S := by
    intro t h
    dsimp only
    rw [(hp t h).2.2,he t h]
    ring
  refine TorusUnit.of_phase g p q (fun t => ?_) (fun s hs => (hp s hs).2.2)
  obtain ⟨l,hl⟩ := ((ha.mul hb).2.2 t).2
  have h := eq.closure ((p.continuous.comp (phase_continuous g)).mul hb.1)
    ((q.continuous.comp (phase_continuous g)).mul ha.1) (ds (translate e v t l))
  dsimp only at h
  rw [phase_fixed hg] at h
  have pn : p.eval (phase g t) ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact mul_ne_zero (hr _ hz) (left_ne_zero_of_mul hl) h.symm
  refine ⟨pn,fun hz => ?_⟩
  rw [hz,zero_mul] at h
  exact mul_ne_zero pn (right_ne_zero_of_mul hl) h

private theorem no_numerator_root (ds : Dense S) (hg : ∃ c : ℝ, e g.val = c • v)
    (ht : Transverse e v S h) {M : ℝ} (hle : ∀ s ∈ S, 1 ≤ M * ‖f s * h s‖)
    {p q : ℂ[X]} (he : ∀ s ∈ S, p.eval (phase g s) = q.eval (phase g s) * f s)
    (hr : ∀ z : ℂ, p.eval z = 0 → q.eval z ≠ 0) (t : RealTorus Λ) : p.eval (phase g t) ≠ 0 := by
  obtain ⟨a,b,ha,hb,hd⟩ := ht
  have hsub : S ⊆ {s | ‖q.eval (phase g s) * b s‖ ≤ M * ‖p.eval (phase g s) * a s‖} := by
    intro s hs
    have hmul := mul_le_mul_of_nonneg_right (hle s hs) (norm_nonneg (q.eval (phase g s) * b s))
    rw [one_mul,mul_assoc,← norm_mul] at hmul
    change ‖_‖ ≤ M * ‖_‖
    rw [he s hs,hd s hs]
    convert hmul using 3
    ring
  obtain ⟨l,hl⟩ := (hb.2.2 t).2
  have hc := closure_minimal hsub (isClosed_le ((q.continuous.comp (phase_continuous g)).mul hb.1).norm
    (continuous_const.mul ((p.continuous.comp (phase_continuous g)).mul ha.1).norm)) (ds (translate e v t l))
  change ‖q.eval (phase g (translate e v t l)) * b _‖ ≤ M * ‖p.eval (phase g (translate e v t l)) * a _‖ at hc
  intro hz
  rw [phase_fixed hg,hz,zero_mul,norm_zero,mul_zero] at hc
  exact (norm_pos_iff.mpr (mul_ne_zero (hr _ hz) hl)).not_ge hc

private theorem denominator_square (ds : Dense S) (hg : g ≠ 0) {k : ℂ} (hk : k ≠ 0)
    (hf : ∀ s ∈ S, f s = k * (‖f s‖ : ℂ)) {p q : ℂ[X]} (hq : q ≠ 0)
    (hp : ∀ t, p.eval (phase g t) ≠ 0) (he : ∀ s ∈ S, p.eval (phase g s) = q.eval (phase g s) * f s) :
    ∃ d u : ℂ[X], q = d ^ 2 * u ∧ ∀ t, u.eval (phase g t) ≠ 0 := by
  have pe (z : Circle) : p.eval (z : ℂ) ≠ 0 := by
    obtain ⟨s,hs⟩ := phase_exists hg z
    rw [← hs]
    exact hp s
  have nd (z : Circle) : k * (‖p.eval (z : ℂ)‖ : ℂ) ≠ 0 :=
    mul_ne_zero hk (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (pe z)))
  have cp : Continuous (fun z : Circle => p.eval (z : ℂ)) := p.continuous.comp continuous_subtype_val
  let K (z : Circle) := p.eval (z : ℂ) / (k * (‖p.eval (z : ℂ)‖ : ℂ))
  have ck : Continuous K := cp.div (continuous_const.mul (Complex.continuous_ofReal.comp cp.norm)) nd
  have eq : Set.EqOn (fun s => q.eval (phase g s) * (k * (‖p.eval (phase g s)‖ : ℂ)))
      (fun s => p.eval (phase g s) * (‖q.eval (phase g s)‖ : ℂ)) S := by
    intro s hs
    dsimp only
    rw [he s hs,norm_mul,Complex.ofReal_mul]
    calc
      _ = q.eval (phase g s) * (k * (‖f s‖ : ℂ)) * (‖q.eval (phase g s)‖ : ℂ) := by ring
      _ = _ := by rw [← hf s hs]
  have hh : ∀ z : Circle, q.eval (z : ℂ) = K z * (‖q.eval (z : ℂ)‖ : ℂ) := by
    intro z
    unfold K
    rw [div_mul_eq_mul_div,eq_div_iff (nd z)]
    obtain ⟨s,hs⟩ := phase_exists hg z
    rw [← hs]
    have cg := phase_continuous g
    exact eq.closure (by fun_prop) (by fun_prop) (ds s)
  obtain ⟨d,u,hd,hu⟩ := circleSquare q K hq ck (fun z => div_ne_zero (pe z) (nd z)) hh
  exact ⟨d,u,hd,fun s => hu ⟨phase g s,mem_sphere_zero_iff_norm.mpr (phase_circle g s)⟩⟩

/-- Clear a quotient with constant phase if multiplying by a transverse
function gives a scalar bounded away from zero. -/
theorem clear (ds : Dense S) (hg : ∃ c : ℝ, e g.val = c • v)
    (ht : Transverse e v S h) (hf : PhaseQuotient S g f) {M : ℝ}
    (hle : ∀ s ∈ S, 1 ≤ M * ‖f s * h s‖) {k : ℂ} (hk : k ≠ 0)
    (hphase : ∀ s ∈ S, f s = k * (‖f s‖ : ℂ)) :
    ∃ d : ℂ[X], (∀ s ∈ S, d.eval (phase g s) ≠ 0) ∧
      TorusUnit S (fun s => d.eval (phase g s) ^ 2 * f s) := by
  by_cases h0 : g = 0
  · subst g
    exact ⟨1,by simp,by simpa using zero_unit ds hf⟩
  obtain ⟨p,q,hp,hr⟩ := hf.reduced
  obtain ⟨a,ha⟩ := ds.nonempty
  have hn : q ≠ 0 := fun hz => (hp a ha).2.1 (by simp [hz])
  have he := fun s hs => (hp s hs).2.2
  have pn := no_numerator_root ds hg ht hle he hr
  obtain ⟨d,u,hd,hu⟩ := denominator_square ds h0 hk hphase hn pn he
  refine ⟨d,fun s hs hz => (hp s hs).2.1 (by simp [hd,hz]),
    TorusUnit.of_phase g p u (fun t => ⟨pn t,hu t⟩) (fun s hs => ?_)⟩
  rw [he s hs,hd,eval_mul,eval_pow]
  ring

end PhaseQuotient
end Langlands.Stabilization.Local.WeightedPadic
