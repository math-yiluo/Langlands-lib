import Langlands.Stabilization.Local.WeightedPadic.BoundedRemoval
import Langlands.Stabilization.Local.WeightedPadic.PhaseDivision

/-! # Removal of bounded poles with line-supported factors -/

noncomputable section
open Classical Polynomial

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral TwistPolynomial

universe v w r t

namespace Wall

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {A : Type r} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {S : Set (RealTorus Λ)} {f : RealTorus Λ → V}

private abbrev atPhase (p : Λ →₀ V) (s : RealTorus Λ) := laurent p (fun x => phase x s)

/-- Replace a factor `d` by a nowhere vanishing one in the presence of
any remaining continuous scalar multiplier `r`. -/
private def Removable (S : Set (RealTorus Λ)) (f : RealTorus Λ → V) (d : RealTorus Λ → ℂ) : Prop :=
  Continuous d ∧ ∀ (r : RealTorus Λ → ℂ), Continuous r → ∀ p : Λ →₀ V,
    (∀ s ∈ S, atPhase p s = (d s * r s) • f s) →
    ∃ (q : Λ →₀ ℂ) (p' : Λ →₀ V), (∀ s, atPhase q s ≠ 0) ∧
      ∀ s ∈ S, atPhase p' s = (atPhase q s * r s) • f s

private theorem good {d : RealTorus Λ → ℂ} (q : Λ →₀ ℂ) (hq : ∀ s, d s = atPhase q s)
    (hd : ∀ s, d s ≠ 0) : Removable S f d := by
  have he : d = atPhase q := funext hq
  subst d
  exact ⟨continuous_imaginary _,fun _ _ p h => ⟨q,p,hd,h⟩⟩

private theorem combine {d b : RealTorus Λ → ℂ} (hd : Removable S f d) (hb : Removable S f b) :
    Removable S f (fun s => d s * b s) := by
  refine ⟨hd.1.mul hb.1,fun r hr p hp => ?_⟩
  obtain ⟨q,p',hq,hp'⟩ := hd.2 _ (hb.1.mul hr) p (fun s hs => by rw [hp s hs,mul_assoc,Pi.mul_apply])
  obtain ⟨k,p'',hk,hp''⟩ := hb.2 (fun s => atPhase q s * r s)
    ((continuous_imaginary q).mul hr) p' (fun s hs => by rw [hp' s hs,Pi.mul_apply,mul_left_comm])
  obtain ⟨u,hu⟩ := (FiniteExpansion.of_laurent k).smul (FiniteExpansion.of_laurent q)
  have hu' (s) : atPhase u s = atPhase k s * atPhase q s := (hu (unitary s)).symm
  refine ⟨u,p'',fun s => by rw [hu']; exact mul_ne_zero (hk s) (hq s),fun s hs => ?_⟩
  rw [hp'' s hs,hu',mul_assoc]

private theorem one : Removable S f (fun _ => 1) :=
  good (Finsupp.single 0 1) (by intro s; simp [atPhase,laurent,phase]) (fun _ => one_ne_zero)

variable (ds : Dense S) (hf : ContinuousOn f S) (hbound : ∃ C : ℝ, ∀ s ∈ S, ‖f s‖ ≤ C)
include ds hf hbound

private theorem cancel_phase (e : E ≃ₗ[ℝ] A) (v : A) (g : Λ)
    (hg : ∀ y : Λ, (∃ c : ℝ, e y.val = c • v) ↔ ∃ k : ℤ, k • g = y)
    (a t : RealTorus Λ) (ht : phase g t ≠ phase g a) :
    Removable S f (fun s => phase g s - phase g a) := by
  let d := fun s => phase g s - phase g a
  have cd : Continuous d := (phase_continuous g).sub continuous_const
  refine ⟨cd,fun r hr p hp => ?_⟩
  obtain ⟨C₀,hC⟩ := hbound
  have hle : S ⊆ {s | ‖atPhase p s‖ ≤ ‖d s * r s‖ * C₀} := by
    intro s hs
    change ‖atPhase p s‖ ≤ _
    rw [hp s hs,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)
  have hzero (s : RealTorus Λ) (hx : phase g s = phase g a) : atPhase p s = 0 := by
    have h := closure_minimal hle (isClosed_le (continuous_imaginary p).norm
      ((cd.mul hr).norm.mul continuous_const)) (ds s)
    change ‖atPhase p s‖ ≤ ‖d s * r s‖ * C₀ at h
    simpa [d,hx] using h
  obtain ⟨q,hq⟩ := divide_phase e v g hg p a hzero
  obtain ⟨l,hl⟩ := eval_finite g (X - C (phase g a))
  have hdl (s : RealTorus Λ) : d s = atPhase l s := by
    have he := hl (unitary s)
    simp only [eval_sub,eval_X,eval_C,val_unitary] at he
    exact he
  have hne : l ≠ 0 := by
    intro h
    apply sub_ne_zero.mpr ht
    exact (hdl t).trans (by simp [h,atPhase,laurent])
  have dd : Dense {s | d s ≠ 0} := by
    simp_rw [hdl]
    exact dense_imaginary hne
  have hh : Set.EqOn (atPhase q) (fun s => r s • f s) (S ∩ {s | d s ≠ 0}) := by
    intro s hs
    apply smul_right_injective _ (show d s ≠ 0 from hs.2)
    have hq' : atPhase p s = d s • atPhase q s := hq (unitary s)
    dsimp only
    rw [← hq',hp s hs.1,smul_smul]
  have hd := ds.inter_of_isOpen_right dd (isOpen_ne_fun cd continuous_const)
  have he := hh.of_subset_closure (continuous_imaginary q).continuousOn
    (hr.continuousOn.smul hf) Set.inter_subset_left (fun s _ => hd s)
  exact one.2 r hr q (fun s hs => by rw [one_mul]; exact he hs)

private theorem remove_polynomial (e : E ≃ₗ[ℝ] A) (v : A) (g : Λ)
    (hg : ∀ y : Λ, (∃ c : ℝ, e y.val = c • v) ↔ ∃ k : ℤ, k • g = y)
    (P : ℂ[X]) (t : RealTorus Λ) (ht : P.eval (phase g t) ≠ 0) :
    Removable S f (fun s => P.eval (phase g s)) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h : ∀ s, P.eval (phase g s) ≠ 0
    · obtain ⟨l,hl⟩ := eval_finite g P
      exact good l (fun s => hl (unitary s)) h
    push Not at h
    obtain ⟨a,ha⟩ := h
    have hne : phase g t ≠ phase g a := fun he => ht (he.symm ▸ ha)
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot (phase g a) from ha)
    rw [hQ,eval_mul] at ht
    have ht' := right_ne_zero_of_mul ht
    have hq : Q ≠ 0 := fun hz => ht' (by rw [hz,eval_zero])
    have hlt : Q.natDegree < n := by
      rw [← hn,hQ,natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C]
      omega
    simp_rw [hQ,eval_mul,eval_sub,eval_X,eval_C]
    exact combine (cancel_phase ds hf hbound e v g hg a t hne) (ih _ hlt Q ht' rfl)

private theorem remove_line (e : E ≃ₗ[ℝ] A) (hl : FullLattice Λ)
    (v : A) (q : Λ →₀ ℂ) (hq : q ≠ 0) (hs : ∀ x ∈ q.support, ∃ c : ℝ, e x.val = c • v) :
    Removable S f (atPhase q) := by
  obtain ⟨g,hg⟩ := generator e hl v
  obtain ⟨b,P,hP⟩ := polynomial_of_line q g (fun x hx => (hg x).mp (hs x hx))
  have he : atPhase q = fun s => phase b s * P.eval (phase g s) := funext fun s => hP (unitary s)
  obtain ⟨t,ht⟩ := (dense_imaginary hq).nonempty
  change atPhase q t ≠ 0 at ht
  rw [he] at ht ⊢
  refine combine (good (Finsupp.single b 1) ?_ (fun s => val_ne (unitary s) b))
    (remove_polynomial ds hf hbound e v g hg P t (right_ne_zero_of_mul ht))
  intro s
  simp [atPhase,laurent]

private theorem remove_product (e : E ≃ₗ[ℝ] A) (hl : FullLattice Λ)
    {ι : Type t} (I : Finset ι) (v : ι → A) (q : ι → Λ →₀ ℂ)
    (h : ∀ i ∈ I, q i ≠ 0 ∧ ∀ x ∈ (q i).support, ∃ c : ℝ, e x.val = c • v i) :
    Removable S f (fun s => ∏ i ∈ I, atPhase (q i) s) := by
  induction I using Finset.induction_on with
  | empty => simpa using (one (S := S) (f := f))
  | @insert i I hi ih =>
    obtain ⟨h₁,h₂⟩ := h i (Finset.mem_insert_self ..)
    simp_rw [Finset.prod_insert hi]
    exact combine (remove_line ds hf hbound e hl _ _ h₁ h₂)
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Wall

/-- Eliminate the phase differences one at a time in any order. -/
theorem boundedRemoval : BoundedRemovalStatement.{v,w,r,t} := by
  intro E _ _ Λ A _ _ _ e hl V _ _ S f ds hf hb ι I v q p h hp
  have hd := Wall.remove_product ds hf hb e hl I v q h
  obtain ⟨k,u,hk,hu⟩ := hd.2 (fun _ => 1) continuous_const p
    (fun s hs => by rw [mul_one]; exact hp s hs)
  exact ⟨u,k,hk,fun s hs => by simpa only [mul_one] using hu s hs⟩

end Langlands.Stabilization.Local.WeightedPadic
