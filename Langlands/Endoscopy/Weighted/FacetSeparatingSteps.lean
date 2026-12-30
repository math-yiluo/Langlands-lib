import Langlands.Endoscopy.Weighted.FacetGradeKernelStepIndex

/-! # Subdivision with separating directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v w : ToralPoint D ℚ} {e : ℕ} {c : D.X →ₗ[ℤ] ℤ}

/-- Reversing the direction preserves weight separation. -/
theorem SeparatesWeights.neg {p : ℕ} (hc : SeparatesWeights R p c) :
    SeparatesWeights R p (-c) := by
  have mem (m : ℤ) (hm : m ∈ insert 0 (Set.range fun a : R => (-c) (D.datum.root a))) :
      -m ∈ insert 0 (Set.range fun a : R => c (D.datum.root a)) := by
    rcases hm with rfl | ⟨a, rfl⟩
    · simp
    · exact Set.mem_insert_of_mem _ ⟨a, by simp⟩
  intro m hm n hn hmn
  have := hc _ (mem n hn) _ (mem m hm) (fun h => hmn.symm (neg_injective h))
  rwa [neg_sub_neg] at this

namespace SeparatingSteps

-- As in `NoCrossing.subdivide`, clear the denominators of all possible crossing times.
private theorem grid_family {J : Type*} [Finite J] (f : J → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, OnGrid n (f j) := by
  classical
  let _ := Fintype.ofFinite J
  refine ⟨∏ j, (f j).den, Finset.prod_pos fun j _ => (f j).pos, fun j => ?_⟩
  exact (show OnGrid (f j).den (f j) from ⟨_, Rat.mul_den_eq_num _⟩).mono
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

private theorem grid_times {J : Type*} [Finite J] (he : 0 < e) (A B : J → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ j z, OnGrid e z → OnGrid n ((z - A j) / B j) := by
  obtain ⟨a, ha, hua⟩ := grid_family (fun j => 1 / (e * B j))
  obtain ⟨b, hb, hub⟩ := grid_family (fun j => A j / B j)
  refine ⟨a * b, mul_pos ha hb, fun j z hz => ?_⟩
  rw [sub_div]
  refine OnGrid.sub ?_ ((hub j).mono (dvd_mul_left b a))
  obtain ⟨m, hm⟩ := hz
  obtain ⟨l, hl⟩ := (hua j).mono (dvd_mul_right a b)
  refine ⟨m * l, ?_⟩
  have he' : (e : ℚ) ≠ 0 := by positivity
  rw [Int.cast_mul, ← hm, ← hl, mul_assoc, ← mul_assoc (e : ℚ),
    mul_one_div, show (e : ℚ) / (e * B j) = 1 / B j from by
      simpa only [mul_one] using mul_div_mul_left 1 (B j) he']
  ring

private theorem grid_step {n l : ℕ} (hn : 0 < n) {A B z : ℚ}
    (hg : OnGrid n ((z - A) / B)) (h : A + l / (n : ℚ) * B < z) :
    A + ((l : ℚ) + 1) / (n : ℚ) * B ≤ z := by
  by_contra! h'
  have hn' : (0 : ℚ) < n := by positivity
  have hh : (l : ℚ) * B < (z - A) * n := by
    rw [← div_lt_iff₀ hn', mul_div_right_comm]
    linarith
  have hh' : (z - A) * n < ((l : ℚ) + 1) * B := by
    rw [← lt_div_iff₀ hn', mul_div_right_comm]
    linarith
  have hB : 0 < B := by linarith
  obtain ⟨m, hm⟩ := hg
  rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at hm
  rw [hm] at hh hh'
  have h₁ : (l : ℤ) < m := by exact_mod_cast (lt_of_mul_lt_mul_right hh hB.le)
  have h₂ : m < (l : ℤ) + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right hh' hB.le)
  omega

/-- The straight-line subdivision of `NoCrossing.subdivide` with its explicit
step size retained. -/
theorem line (he : 0 < e) (hv : t.Position v) (hw : t.Position w) :
    ∃ (n : ℕ) (p : ℕ → ToralPoint D ℚ), 0 < n ∧ p 0 = v ∧ p n = w ∧
      (∀ l, t.Position (p l)) ∧ (∀ l, NoCrossing R e (p l) (p (l + 1))) ∧
      ∀ l χ, p (l + 1) χ - p l χ = (w χ - v χ) / n := by
  let A := fun j : Option R × Option R => coordShift v j.1 - coordShift v j.2
  let B := fun j : Option R × Option R => coordShift w j.1 - coordShift w j.2 - A j
  obtain ⟨n, hn, hn'⟩ := grid_times he A B
  let p := fun l : ℕ => v + ((l : ℚ) / n) • (w - v)
  have hp (l : ℕ) (a : Option R) : coordShift (p l) a =
      coordShift v a + l / (n : ℚ) * (coordShift w a - coordShift v a) := by
    cases a <;> simp [coordShift, p]
  refine ⟨n, p, hn, by simp [p], by simp [p, hn.ne'], ?_, ?_, ?_⟩
  · intro l τ a
    have ht := hv τ a
    have ht' := hw τ a
    simp only [p, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [show w (D.datum.root (t.index τ a)) - v (D.datum.root (t.index τ a)) =
      w (D.datum.root a) - v (D.datum.root a) by linarith]
    linarith
  · intro l a b s u hs hu h
    have hf (j : ℕ) : A (a, b) + j / (n : ℚ) * B (a, b) =
        coordShift (p j) a - coordShift (p j) b := by
      rw [hp, hp]
      dsimp [A, B]
      ring
    have hstep := grid_step (l := l) hn (hn' (a, b) (u - s) (hu.sub hs))
      (by rw [hf]; linarith)
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, hf] at hstep
    linarith

  · intro l χ
    simp only [p, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- If a function is constant on each short step along a separating direction,
it is constant along that direction for arbitrary displacements on the roots. -/
theorem on_line {β : Type*} (M : ∀ v, t.Position v → β) (he : 0 < e)
    (hstep : ∀ {v w : ToralPoint D ℚ} (hv : t.Position v) (hw : t.Position w),
      NoCrossing R e v w → ∀ (c : D.X →ₗ[ℤ] ℤ) (δ : ℚ), 0 < δ →
      (∀ τ χ, c (t.weight τ χ) = c χ) → SeparatesWeights R (ringChar k) c →
      (∀ a : R, w (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a)) →
      M v hv = M w hw)
    (hv : t.Position v) (hw : t.Position w) (hi : ∀ τ χ, c (t.weight τ χ) = c χ)
    (hc : SeparatesWeights R (ringChar k) c) {δ : ℚ} (hδ : 0 < δ)
    (hs : ∀ a : R, w (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a)) :
    M v hv = M w hw := by
  obtain ⟨n, p, hn, h₀, h₁, hp, hnc, hdiff⟩ := line he hv hw
  have h (l : ℕ) : M v hv = M (p l) (hp l) := by
    induction l with
    | zero => subst v; rfl
    | succ l ih =>
      refine ih.trans (hstep (hp l) (hp (l+1)) (hnc l) c (δ / n) (by positivity) hi hc ?_)
      intro a
      rw [hdiff, hs, div_mul_eq_mul_div]
  subst w
  exact h n

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {b : Words W} {N : ℕ}

/-- To compare positions by short separating steps, successively make one more
root value agree with the destination and retain all previous agreements. -/
theorem constant (hd : SeparatingDirectionStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hn : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (hr : C.Realizes t) (he : 0 < e)
    {β : Type*} (M : ∀ v, t.Position v → β)
    (hstep : ∀ {v w : ToralPoint D ℚ} (hv : t.Position v) (hw : t.Position w),
      NoCrossing R e v w → ∀ (c : D.X →ₗ[ℤ] ℤ) (δ : ℚ), 0 < δ →
      (∀ τ χ, c (t.weight τ χ) = c χ) → SeparatesWeights R (ringChar k) c →
      (∀ a : R, w (D.datum.root a) - v (D.datum.root a) = δ * c (D.datum.root a)) →
      M v hv = M w hw)
    (hv : t.Position v) (hw : t.Position w) : M v hv = M w hw := by
  classical
  let diff (z : ToralPoint D ℚ) : Finset R :=
    (Set.toFinite {a : R | z (D.datum.root a) ≠ w (D.datum.root a)}).toFinset
  have mem (z : ToralPoint D ℚ) (a : R) :
      a ∈ diff z ↔ z (D.datum.root a) ≠ w (D.datum.root a) := by simp [diff]
  suffices ∀ n : ℕ, ∀ (v : ToralPoint D ℚ) (hv : t.Position v),
      (diff v).card ≤ n → M v hv = M w hw from this _ v hv le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv hn'
    by_cases hm : ∃ a : R, v (D.datum.root a) ≠ w (D.datum.root a)
    · obtain ⟨c, hi, hc, hz, a, ha⟩ := hd hp hn hb hr hv hw hm
      have ha' : v (D.datum.root a) ≠ w (D.datum.root a) := fun h => ha (hz a h)
      let δ := (w (D.datum.root a) - v (D.datum.root a)) / (c (D.datum.root a) : ℚ)
      have ha₀ : (c (D.datum.root a) : ℚ) ≠ 0 := by exact_mod_cast ha
      have hδ : δ ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha'.symm) ha₀
      let z := step v c δ
      have hstep' (χ : D.X) : z χ - v χ = δ * c χ := by
        unfold z
        rw [step_apply, add_sub_cancel_left]
      have hpos : t.Position z := by
        intro τ j
        unfold z
        have hμ : c (D.datum.root (t.index τ j)) = c (D.datum.root j) := by
          rw [← t.root, hi]
        rw [step_apply, step_apply, hμ, add_right_comm, hv τ j]
      have hss : diff z ⊂ diff v := by
        constructor
        · intro j hj
          rw [mem] at hj ⊢
          intro h
          exact hj (by simp [z, step_apply, hz j h, h])
        · intro h
          apply (mem z a).mp (h ((mem v a).mpr ha'))
          have h := hstep' (D.datum.root a)
          unfold δ at h
          rw [div_mul_cancel₀ _ ha₀] at h
          exact sub_left_inj.mp h
      refine Eq.trans ?_ (ih _ (lt_of_lt_of_le (Finset.card_lt_card hss) hn') z hpos le_rfl)
      rcases lt_or_gt_of_ne hδ with hlt | hgt
      · refine on_line M he hstep hv hpos (c := -c) (by simp [hi]) hc.neg (neg_pos.mpr hlt) ?_
        intro j
        rw [hstep', LinearMap.neg_apply, Int.cast_neg, neg_mul_neg]
      · exact on_line M he hstep hv hpos hi hc hgt (fun j => hstep' _)
    · push Not at hm
      refine on_line M he hstep hv hw (c := 0) (by simp) ?_ one_pos ?_
      · intro m hm n hn hne
        have hzero (z : ℤ) (hz : z ∈ insert 0 (Set.range fun a : R => (0 : D.X →ₗ[ℤ] ℤ) (D.datum.root a))) : z = 0 := by
          rcases hz with rfl | ⟨a, rfl⟩ <;> rfl
        exact (hne ((hzero m hm).trans (hzero n hn).symm)).elim
      · intro a
        simp [hm a]

end SeparatingSteps
end Langlands.Endoscopy.Weighted.Facet
