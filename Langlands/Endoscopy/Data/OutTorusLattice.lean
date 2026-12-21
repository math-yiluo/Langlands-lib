import Langlands.Endoscopy.Data.OutTorusRoots
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Lifting a fixed point of the adjoint torus -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator
open Langlands.LinearLieGroup NormedSpace

namespace Langlands.Endoscopy.Data.OutTorusLattice

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
variable {g : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
  {t : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {α : Module.Dual ℝ t} {H₀ : t} {X d : Matrix (Fin n) (Fin n) ℂ}

private def phase (a : ℝ) : ℂ := Complex.exp (Complex.I * a)

private lemma phase_sub (a b : ℝ) : phase (a - b) = 1 ↔ phase a = phase b := by
  rw [phase, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
  rfl

private lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma exp_commute_iff (hX : HasWeight t α X) (hne : X ≠ 0) (H : t) :
    Commute (exp (H : Mat)) X ↔ phase (α H) = 1 := by
  let z := Complex.I * (α H : ℂ)
  have h : SemiconjBy X (algebraMap ℂ Mat z + (H : Mat)) (H : Mat) := by
    change X * _ = _ * X
    rw [mul_add, ← Algebra.commutes z X, ← Algebra.smul_def]
    exact (sub_eq_iff_eq_add.mp (hX.smul_I H)).symm
  have he := h.exp_right.eq
  rw [exp_add_of_commute (Algebra.commutes z (H : Mat)), ← algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ, ← mul_assoc, ← Algebra.commutes (Complex.exp z) X,
    ← Algebra.smul_def] at he
  change (phase (α H) • X) * exp (H : Mat) = exp (H : Mat) * X at he
  constructor
  · intro hc
    apply smul_left_injective ℂ hne
    change phase (α H) • X = (1 : ℂ) • X
    rw [one_smul]
    exact (isUnit_exp (H : Mat)).mul_right_cancel (he.trans hc.eq)
  · intro hp
    rw [hp, one_smul] at he
    exact he.symm

private lemma commute_of_simple (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (hr : ∀ X ∈ skew g, Commute X (H₀ : Mat) → X ∈ t) (H : t)
    (h : ∀ α, Simple g t H₀ α → phase (α H) = 1) :
    ∀ X ∈ g, Commute (exp (H : Mat)) X := by
  have pos : ∀ β, Weight g t β → 0 < β H₀ → phase (β H) = 1 := by
    intro β hβ hp
    refine positive_induction (fun γ => phase (γ H) = 1) h ?_ hβ hp
    intro γ δ hγ hδ
    rw [LinearMap.add_apply, phase_add, hγ, hδ, one_mul]
  apply commute_of_weights hg ht
  intro β X hx hn hw
  rw [exp_commute_iff hw hn]
  have hβ : Weight g t β := ⟨X, hx, hn, hw⟩
  rcases lt_trichotomy (β H₀) 0 with hlt | he | hgt
  · have hneg := pos (-β) (hβ.neg hs ht) (by simpa using hlt)
    simpa [phase, Complex.exp_neg] using hneg
  · simp [hβ.eq_zero hs ht hr he, phase]
  · exact pos β hβ hgt

/-- The action of conjugation by `d` on the real torus algebra. -/
private def rotate (d : Mat) (hdt : ∀ X ∈ t, d * X * star d ∈ t) : Module.End ℝ t where
  toFun H := ⟨_, hdt _ H.2⟩
  map_add' H K := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' r H := Subtype.ext (by simp)

private lemma rotate_iterate (hdt : ∀ X ∈ t, d * X * star d ∈ t) (k : ℕ) (H : t) :
    ((rotate d hdt)^[k] H : Mat) = d ^ k * (H : Mat) * star (d ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change d * ((rotate d hdt)^[k] H : Mat) * star d = _
    rw [ih, pow_succ', star_mul]
    simp only [mul_assoc]

private lemma stable_star {K : Set Mat} (hd : d ∈ unitary _) {m : ℕ} (hm : 0 < m)
    (hdm : d ^ m = 1) (hK : ∀ X ∈ K, d * X * star d ∈ K) :
    ∀ X ∈ K, star d * X * star (star d) ∈ K := by
  have hd' : star d = d ^ (m - 1) := by
    calc
      star d = star d * d ^ m := by rw [hdm, mul_one]
      _ = d ^ (m - 1) := by
        rw [show d ^ m = d * d ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm],
          ← mul_assoc, hd.1, one_mul]
  intro X hX
  suffices ∀ k : ℕ, d ^ k * X * star (d ^ k) ∈ K by rw [hd']; exact this _
  intro k
  induction k with
  | zero => simpa using hX
  | succ k ih => simpa only [pow_succ', star_mul, mul_assoc] using hK _ ih

private lemma undo (hd : d ∈ unitary _) (U : Mat) :
    star d * (d * U * star d) * star (star d) = U := by
  rw [star_star, mul_assoc, mul_assoc, hd.1, mul_one, ← mul_assoc, hd.1, one_mul]

private lemma pull_weight (hd : d ∈ unitary _) (hdt : ∀ X ∈ t, d * X * star d ∈ t)
    (hsg : ∀ X ∈ g, star d * X * star (star d) ∈ g)
    (ha : Weight g t α) : Weight g t (α.comp (rotate d hdt)) := by
  obtain ⟨X, hx, hn, hw⟩ := ha
  refine ⟨_, hsg _ hx, ?_, ?_⟩
  · intro e
    apply hn
    rw [star_star] at e
    simpa [e] using (undo (Unitary.star_mem_iff.mpr hd) X).symm
  intro H
  have h := congrArg (fun W : Mat => star d * W * star (star d)) (hw (rotate d hdt H))
  have hmul (U V : Mat) : star d * (U * V) * star (star d) =
      star d * U * star (star d) * (star d * V * star (star d)) := by
    rw [star_star, mul_assoc (star d * U) d, ← mul_assoc d (star d * V),
      ← mul_assoc d (star d), hd.2, one_mul]
    simp only [mul_assoc]
  have hherm : star d * herm (rotate d hdt H : Mat) * star (star d) = herm (H : Mat) := by
    change star d * herm (d * (H : Mat) * star d) * star (star d) = _
    rw [herm, mul_smul_comm, smul_mul_assoc, undo hd]
    rfl
  simp only [mul_sub, sub_mul, hmul, hherm, mul_smul_comm, smul_mul_assoc] at h
  exact h

private lemma pull_simple (hd : d ∈ unitary _) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    (hdg : ∀ X ∈ g, d * X * star d ∈ g) (hdt : ∀ X ∈ t, d * X * star d ∈ t)
    (hf : rotate d hdt H₀ = H₀) (ha : Simple g t H₀ α) :
    Simple g t H₀ (α.comp (rotate d hdt)) := by
  have hsg := stable_star (K := g) hd hm hdm hdg
  have hst := stable_star (K := t) hd hm hdm hdt
  let σ := rotate d hdt
  let τ := rotate (star d) hst
  have hτσ (H : t) : τ (σ H) = H := Subtype.ext (undo hd (H : Mat))
  have hστ (H : t) : σ (τ H) = H := by
    apply Subtype.ext
    change d * (star d * (H : Mat) * star (star d)) * star d = (H : Mat)
    simpa only [star_star] using undo (Unitary.star_mem_iff.mpr hd) (H : Mat)
  have ht₀ : τ H₀ = H₀ := by simpa only [show σ H₀ = H₀ from hf] using hτσ H₀
  have hb : ∀ β, Weight g t β → Weight g t (β.comp τ) := fun β hβ =>
    pull_weight (Unitary.star_mem_iff.mpr hd) hst (by simpa only [star_star] using hdg) hβ
  refine ⟨pull_weight hd hdt hsg ha.1, by simpa only [LinearMap.comp_apply, hf] using ha.2.1, ?_⟩
  intro β γ hβ hγ pβ pγ e
  apply ha.2.2 _ _ (hb β hβ) (hb γ hγ) (by simpa [ht₀]) (by simpa [ht₀])
  ext H
  have he := LinearMap.congr_fun e (τ H)
  change α (σ (τ H)) = β (τ H) + γ (τ H) at he
  rw [hστ] at he
  exact he

/-- Averaging changes no linear functional that is constant on the orbit. -/
private lemma average {V : Type} [AddCommGroup V] [Module ℝ V]
    (σ : Module.End ℝ V) {m : ℕ} (hm : 0 < m) (Z : V) (hσ : σ^[m] Z = Z) :
    ∃ W, σ W = W ∧ ∀ (α : Module.Dual ℝ V) (a : ℝ),
      (∀ i : ℕ, α (σ^[i] Z) = a) → α W = a := by
  refine ⟨(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, σ^[i] Z, ?_, ?_⟩
  · rw [map_smul, map_sum]
    congr 1
    have h := (Finset.sum_range_succ' (fun i => σ^[i] Z) m).symm.trans
      (Finset.sum_range_succ (fun i => σ^[i] Z) m)
    simp only [hσ, Function.iterate_zero_apply] at h
    simpa only [Function.iterate_succ_apply'] using add_right_cancel h
  · intro α a h
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [map_smul, map_sum]
    simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hm', one_mul]

/-- A fixed adjoint-torus point has a logarithm fixed by the twist, modulo an
exponential centralizing the Lie algebra. The regular fixed element `H₀` orders the weights. -/
theorem exists_fixed (g : Submodule ℂ Mat)
    (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g) (hs : ∀ X ∈ g, Xᴴ ∈ g)
    (t : Submodule ℝ Mat) (ht : IsMaximalCommutative (skew g) t)
    (d : Mat) (hd : d ∈ unitary _) (m : ℕ) (hm : 0 < m) (hdm : d ^ m = 1)
    (hdg : ∀ X ∈ g, d * X * star d ∈ g) (hdt : ∀ X ∈ t, d * X * star d ∈ t)
    (H₀ : Mat) (h₀ : H₀ ∈ t) (hf : d * H₀ * star d = H₀)
    (hr : ∀ X ∈ skew g, Commute X H₀ → X ∈ t)
    (Y : Mat) (hY : Y ∈ t) (hcentral : ∀ X ∈ g, Commute (exp (d * Y * star d - Y)) X) :
    ∃ Y₁ ∈ t, d * Y₁ * star d = Y₁ ∧ ∀ X ∈ g, Commute (exp (Y - Y₁)) X := by
  let J : t := ⟨H₀, h₀⟩
  let T : t := ⟨Y, hY⟩
  let σ := rotate d hdt
  have hfix : σ J = J := Subtype.ext hf
  have hreg : ∀ X ∈ skew g, Commute X (J : Mat) → X ∈ t := hr
  have hphase : ∀ α, Weight g t α → phase (α (σ T)) = phase (α T) := by
    rintro α ⟨X, hx, hn, hw⟩
    rw [← phase_sub, ← map_sub]
    exact (exp_commute_iff hw hn (σ T - T)).mp (hcentral _ hx)
  let a : Module.Dual ℝ t → ℝ := fun α => Function.invFun phase (phase (α T))
  obtain ⟨Z, hZ⟩ := prescribe hg hs ht hreg a
  have heval : ∀ i : ℕ, ∀ α, Simple g t J α → α (σ^[i] Z) = a α := by
    intro i
    induction i with
    | zero => exact hZ
    | succ i ih =>
      intro α ha
      rw [Function.iterate_succ_apply']
      have hp : Simple g t J (α.comp σ) := pull_simple hd hm hdm hdg hdt hfix ha
      change (α.comp σ) (σ^[i] Z) = _
      rw [ih _ hp]
      simp only [a, LinearMap.comp_apply, hphase _ ha.1]
  have hσ : σ^[m] Z = Z := by
    apply Subtype.ext
    rw [show (σ^[m] Z : Mat) = _ from rotate_iterate hdt m Z, hdm, star_one, one_mul, mul_one]
  obtain ⟨W, hW, hval⟩ := average σ hm Z hσ
  refine ⟨W, W.2, congrArg Subtype.val hW, commute_of_simple hg hs ht hreg (T - W) ?_⟩
  intro α ha
  rw [map_sub, phase_sub, hval α (a α) (fun i => heval i α ha)]
  exact Function.apply_invFun_apply.symm

end Langlands.Endoscopy.Data.OutTorusLattice
