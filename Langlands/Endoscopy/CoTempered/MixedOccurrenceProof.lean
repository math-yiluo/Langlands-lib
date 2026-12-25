import Langlands.Endoscopy.CoTempered.MixedOccurrence

/-! # The pair of Jacquet derivatives at the last length -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints MixedEndpoint MixedOccurrence
open scoped Classical
universe u v w
namespace MixedOccurrence
variable {U : Type w}

private theorem on_support (P : Module.End ℕ (U →₀ ℕ)) {v : U →₀ ℕ} {z : U}
    (h : v z ≠ 0) (hn : P (atom z) ≠ 0) : P v ≠ 0 := by
  have hv : atom z ≤ v := by
    intro a
    by_cases ha : z = a
    · subst a
      simp only [atom, Finsupp.single_eq_same]
      omega
    · simp [atom, ha]
  obtain ⟨v', hv'⟩ := exists_add_of_le hv
  rw [hv', map_add]
  intro hz
  apply hn
  ext a
  have he := DFunLike.congr_fun hz a
  simp only [Finsupp.add_apply, Finsupp.zero_apply] at he ⊢
  omega

private theorem offset_add {x : ℝ} {y : ℤ} {t l : ℕ}
    (h : 2 * (x + (y : ℝ)) + ((t + 2 * (l + 1) : ℕ) : ℝ) = 1) :
    2 * (x + ((y+1 : ℤ) : ℝ)) + ((t + 2 * l : ℕ) : ℝ) = 1 := by
  push_cast at h ⊢
  linarith

private theorem positive {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {ρ : T.CuspidalDatum.{max u v,u}} {x : ℝ}
    {N D : ℕ → Module.End ℕ (U →₀ ℕ)} {A : Equiv.Perm U} {t : ℕ}
    (H : Negative.{u,v,w} F T ρ x N (fun e => t ≤ e)) (ht : 2 ≤ t)
    (hA : ∀ e, t ≤ e → ECR.AubertDerivative A (N e) (D e))
    (l : ℕ) (a : Multisegment) (y : ℤ) (z : U) (hz : H.rel a z)
    (hx : 2 * (x + (y : ℝ)) + ((t + 2*l : ℕ) : ℝ) = 1)
    (hr : HNTRuns.Run.{u,v} F T ρ x 2 (l+1) a y) :
    (D t ^ 2) (above D t l (atom (A z))) ≠ 0 := by
  induction l generalizing a y z with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at hx
    obtain ⟨a', h, _⟩ := hr
    obtain ⟨z', _, hv⟩ := H.extract a z hz y t le_rfl ht hx 2 a' h
    change (D t ^ 2) (Finsupp.single (A z) 1) ≠ 0
    exact mt ((hA t le_rfl).power_zero_iff 2 z).mpr (fun h0 => hv (by unfold atom; rw [h0]; rfl))
  | succ l ih =>
    let e := t + 2*(l+1)
    have he : t ≤ e := by unfold e; omega
    obtain ⟨a', h, hr'⟩ := hr
    obtain ⟨z', hz', hv⟩ := H.extract a z hz y e he (ht.trans he) hx 2 a' h
    have hv' : (D e ^ 2) (atom (A z)) (A z') ≠ 0 := by
      have hval := (hA e he).power 2 (atom z)
      unfold atom at hval ⊢
      rw [ECR.aubertAction_single] at hval
      rwa [← hval, ECR.aubertAction_apply]
    exact on_support (D t ^ 2 * above D t l) hv' (ih a' (y+1) z' hz' (offset_add hx) hr')
end MixedOccurrence

/-- Nonvanishing of the entire run on the smaller mixed member. -/
theorem mixedOccurrence : MixedOccurrenceStatement.{u,v,w} := by
  intro hp hr p inst F T ρ x U N D A n t H a c z w ht htn hpar hx hz hw hA hzero
  have heq : n = t + 2*((n-t)/2) := by omega
  have hvan : ∀ y : ℤ, y < c + (((n-t)/2 + 1 : ℕ) : ℤ) → unmatched a y = 0 := by
    intro y hy
    let e := ((n : ℤ) - 2*(y-c)).toNat
    have he : t ≤ e := by unfold e; omega
    have he' : e % 2 = t % 2 := by unfold e; omega
    have hy' : 2 * (x + (y : ℝ)) + (e : ℝ) = 1 := by
      have hcast : (e : ℝ) = (n : ℝ) - 2*((y : ℝ)-(c : ℝ)) := by
        exact_mod_cast (show (e : ℤ) = (n : ℤ) - 2*(y-c) by unfold e; omega)
      rw [hcast]
      linarith
    have hhead : Highest.{u,v} F T ρ x a y (unmatched a y).card (leftDerivative a y) := by
      intro i j π π'
      simpa only [doubled, add_zero] using (hp F T ρ x a (y+1) 0).1 y (by omega) π π'
    obtain ⟨z', _, hv⟩ := H.extract a z hz y e he (ht.trans he) hy' _ _ hhead
    apply Multiset.card_eq_zero.mp
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have h0 : (N e ^ (unmatched a y).card) (Finsupp.single z 1) = 0 := by
      rw [(hA e he).power_zero_iff, hk, pow_succ, Module.End.mul_apply]
      exact (congrArg (D e ^ k) (hzero e he he')).trans (map_zero _)
    exact hv (by unfold atom; rw [h0]; rfl)
  have run := (hr hp F T ρ x a c (n/2)).2 ((n-t)/2+1) (by omega) hvan
  have hpos := MixedOccurrence.positive H ht hA ((n-t)/2) _ c w hw (by rwa [← heq]) run
  refine ⟨hpos, fun P hP hn => hpos ?_⟩
  rw [hP, map_smul, hn, smul_zero]

end Langlands.Endoscopy.CoTempered
