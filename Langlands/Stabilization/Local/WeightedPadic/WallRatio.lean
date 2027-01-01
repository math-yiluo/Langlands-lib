import Langlands.Stabilization.Local.WeightedPadic.PhaseDivision

/-! # Restricting a rational function constant along a wall -/

noncomputable section
open Classical Polynomial Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic.Wall
open Spectral TwistPolynomial
open private orbit_analytic frequency_zero from Langlands.Stabilization.Local.WeightedPadic.WallLaurentProjection
open private offsets val_nsmul from Langlands.Stabilization.Local.WeightedPadic.PhaseDivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {S : Set (RealTorus Λ)} {f : RealTorus Λ → ℂ}

omit [FiniteDimensional ℝ A] in
private theorem project_local (e : E ≃ₗ[ℝ] A) (v : A) (x : Λ) (p q : Λ →₀ ℂ)
    (z : ComplexTwist Λ) (c : ℂ)
    (h : ∀ᶠ l in 𝓝 0, orbit e v p z l = orbit e v q z l * c) :
    laurent (project e v x p) (twistValues z) = laurent (project e v x q) (twistValues z) * c := by
  have ha : AnalyticOnNhd ℝ (fun l => orbit e v q z l * c) Set.univ :=
    fun l hl => (orbit_analytic e v q z l hl).mul analyticAt_const
  have he := (orbit_analytic e v p z).eq_of_eventuallyEq ha (z₀ := 0) h
  have hf := fiber_eq (frequency e v) (frequency_zero e v) (frequency_add e v)
    (frequency e v x) p.support q.support (fun i => twistValues z i • p i)
    (fun i => (twistValues z i • q i) • c) (by
      intro t
      simpa only [orbit, Finset.sum_mul, smul_eq_mul, mul_assoc] using congrFun he t)
  apply mul_left_cancel₀ (val_ne z x)
  rw [← mul_assoc,← smul_eq_mul,← smul_eq_mul (twistValues z x),project_eval,hf,
    ← Finset.sum_smul,← project_eval,smul_eq_mul]

section

private theorem polynomial_common (g b : Λ) (n : Λ → ℕ) (p : Λ →₀ ℂ)
    (h : ∀ y ∈ p.support, y = b + n y • g) :
    ∃ P : ℂ[X], ∀ s : RealTorus Λ,
      laurent p (twistValues (unitary s)) = phase b s * P.eval (phase g s) := by
  refine ⟨∑ y ∈ p.support, monomial (n y) (p y),fun s => ?_⟩
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  dsimp only
  rw [eval_monomial,smul_eq_mul,show twistValues (unitary s) y = phase b s * phase g s ^ n y by
    conv => lhs; rw [h y hy,val_add,val_nsmul,val_unitary,val_unitary]]
  ring

private theorem dense_eval (g : Λ) (P : ℂ[X]) (t : RealTorus Λ) (ht : P.eval (phase g t) ≠ 0) :
    Dense {s | P.eval (phase g s) ≠ 0} := by
  obtain ⟨l,hl⟩ := eval_finite g P
  have h (s : RealTorus Λ) : P.eval (phase g s) = laurent l (fun x => phase x s) := hl (unitary s)
  simp_rw [h]
  apply dense_imaginary
  intro hz
  apply ht
  simp [h t,hz,laurent]

private theorem regular_ratio (ds : Dense S) (hf : ContinuousOn f S) (hn : ∀ s ∈ S, f s ≠ 0)
    (g : Λ) (P Q : ℂ[X]) (t : RealTorus Λ) (ht : Q.eval (phase g t) ≠ 0)
    (h : ∀ s ∈ S, P.eval (phase g s) = Q.eval (phase g s) * f s) :
    ∃ p q : ℂ[X], ∀ s ∈ S, p.eval (phase g s) ≠ 0 ∧ q.eval (phase g s) ≠ 0 ∧
      p.eval (phase g s) = q.eval (phase g s) * f s := by
  induction hQ : Q.natDegree using Nat.strong_induction_on generalizing P Q with
  | h n ih =>
    by_cases he : ∀ s ∈ S, Q.eval (phase g s) ≠ 0
    · refine ⟨P,Q,fun s hs => ⟨?_,he s hs,h s hs⟩⟩
      rw [h s hs]
      exact mul_ne_zero (he s hs) (hn s hs)
    push Not at he
    obtain ⟨a,ha,hz⟩ := he
    have hz' : P.eval (phase g a) = 0 := by rw [h a ha,hz,zero_mul]
    let L := X - C (phase g a)
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (phase g a) from hz')
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot (phase g a) from hz)
    rw [hq,eval_mul] at ht
    have hne := right_ne_zero_of_mul ht
    have hlt : q.natDegree < n := by
      rw [← hQ,hq,natDegree_mul (X_sub_C_ne_zero _) (show q ≠ 0 from fun h0 => hne (by simp [h0])),
        natDegree_X_sub_C]
      omega
    refine ih _ hlt p q hne ?_ rfl
    have ce (r : ℂ[X]) : Continuous (fun s => r.eval (phase g s)) :=
      r.continuous.comp (phase_continuous g)
    have hd := ds.inter_of_isOpen_right (dense_eval g L t (left_ne_zero_of_mul ht))
      (isOpen_ne_fun (ce L) continuous_const)
    have hx : Set.EqOn (fun s => p.eval (phase g s)) (fun s => q.eval (phase g s) * f s)
        (S ∩ {s | L.eval (phase g s) ≠ 0}) := by
      intro s hs
      apply mul_left_cancel₀ (show L.eval (phase g s) ≠ 0 from hs.2)
      simpa only [hp,hq,eval_mul,mul_assoc] using h s hs.1
    exact fun s hs => hx.of_subset_closure (ce p).continuousOn ((ce q).continuousOn.mul hf)
      Set.inter_subset_left (fun y _ => hd y) hs
end

/-- A quotient constant on local wall translates descends to a quotient of
ordinary polynomials in the phase of the specified generator. -/
theorem polynomial_ratio (e : E ≃ₗ[ℝ] A) (v : A) (g : Λ)
    (hg : ∀ y : Λ, (∃ c : ℝ, e y.val = c • v) ↔ ∃ k : ℤ, k • g = y)
    (ds : Dense S) (hf : ContinuousOn f S) (hn : ∀ s ∈ S, f s ≠ 0)
    (p q : Λ →₀ ℂ) (hq : ∀ s ∈ S, laurent q (twistValues (unitary s)) ≠ 0)
    (h : ∀ s ∈ S, ∀ᶠ l in 𝓝 0,
      orbit e v p (unitary s) l = orbit e v q (unitary s) l * f s) :
    ∃ P Q : ℂ[X], ∀ s ∈ S, P.eval (phase g s) ≠ 0 ∧ Q.eval (phase g s) ≠ 0 ∧
      P.eval (phase g s) = Q.eval (phase g s) * f s := by
  obtain ⟨t,ht⟩ := ds.nonempty
  obtain ⟨x,hx⟩ := exists_project e v q (unitary t) (hq t ht)
  let I := (project e v x p).support ∪ (project e v x q).support
  obtain ⟨b,n,hb⟩ := offsets I 0 g (by
    intro y hy
    rw [sub_zero,← hg]
    exact (Finset.mem_union.mp hy).elim (project_line e v x p) (project_line e v x q))
  obtain ⟨P,hP⟩ := polynomial_common g b n (project e v x p)
    (fun y hy => hb y (Finset.mem_union_left _ hy))
  obtain ⟨Q,hQ⟩ := polynomial_common g b n (project e v x q)
    (fun y hy => hb y (Finset.mem_union_right _ hy))
  rw [hQ] at hx
  refine regular_ratio ds hf hn g P Q t (right_ne_zero_of_mul hx) ?_
  intro s hs
  have he := project_local e v x p q (unitary s) (f s) (h s hs)
  rw [hP,hQ,mul_assoc] at he
  exact mul_left_cancel₀ (show phase b s ≠ 0 from val_ne (unitary s) b) he

end Langlands.Stabilization.Local.WeightedPadic.Wall
