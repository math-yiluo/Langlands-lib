import Langlands.Endoscopy.CoTempered.MixedGap

/-! # Descent of the centered segment and its tempered constituents -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedEndpoint
open scoped Classical
universe w v a i o r
namespace MixedGap

private theorem cancel {U : Type a} {x y : U →₀ ℕ} (h : 2 • x = 2 • y) : x = y := by
  ext u
  have he := DFunLike.congr_fun h u
  simp only [Finsupp.smul_apply, smul_eq_mul] at he
  omega

private theorem support {U : Type a} (P : Module.End ℕ (U →₀ ℕ)) {v : U →₀ ℕ} {z : U}
    (h : v z ≠ 0) : P (atom z) ≤ P v := by
  have hv : atom z ≤ v := by
    intro a
    by_cases ha : z = a
    · subst a
      simp only [atom, Finsupp.single_eq_same]
      omega
    · simp [atom, ha]
  obtain ⟨v',hv'⟩ := exists_add_of_le hv
  rw [hv', map_add]
  exact le_self_add

variable {W : Type w} {X : JacquetSpectrum.{w,v,a} W} {b : W} {n d : ℕ}
  {G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)} {L : Module.End ℕ (X.U →₀ ℕ)}
  {σ : X.Rep} {T : X.U} (H : Steps.{w,v,a,i,o,r} X b n d G Q L σ T)
include H

private theorem shrink (e : ℕ) (he : d < e) (hu : e ≤ n) (hp : e % 2 = d % 2)
    (z : X.U) (hz : X.jac b e (atom z) = 0) :
    Q e (G e (atom z)) = G (e-2) (atom z) := by
  obtain ⟨U,V,h⟩ := H.pair e he hu hp
  apply cancel
  rw [← H.divided e he hu hp]
  have hr := h.top (v := atom z) (w := atom z) (n := 0)
    (by simpa using hz) (by simp)
  simpa only [Nat.zero_add, show Nat.factorial 2 = 2 by decide] using hr

private theorem transport (l : ℕ) (hu : d + 2*l ≤ n) (z : X.U)
    (hz : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → X.jac b e (atom z) = 0) :
    descend Q d l (G (d + 2*l) (atom z)) = G d (atom z) := by
  induction l with
  | zero => simp [descend]
  | succ l ih =>
    rw [descend, Module.End.mul_apply, shrink H _ (by omega) hu (by omega) z
      (hz _ (by omega) hu (by omega)), show d + 2*(l+1) - 2 = d + 2*l by omega]
    exact ih (by omega)

private theorem through (l : ℕ) (hu : d + 2*l ≤ n) (v : X.U →₀ ℕ) :
    descend Q d l (L v) = L (descend Q d l v) := by
  induction l generalizing v with
  | zero => simp [descend]
  | succ l ih =>
    let e := d + 2*(l+1)
    have hd : d < e := by unfold e; omega
    have hp : e % 2 = d % 2 := by unfold e; omega
    have hc : Q e (L v) = L (Q e v) := by
      apply cancel
      rw [← map_smul L, ← H.divided e hd hu hp, ← H.divided e hd hu hp, sq,
        Module.End.mul_apply, Module.End.mul_apply, H.commute e hd hu hp, H.commute e hd hu hp]
    rw [descend, Module.End.mul_apply, hc, Module.End.mul_apply, ih (by omega)]

private theorem count {e : ℕ} (he : d ≤ e) (hu : e ≤ n) (hp : e % 2 = d % 2)
    (ha : (b,e) ∉ X.param σ) {τ : X.Rep} (hτ : G e (atom (X.code σ)) (X.code τ) ≠ 0) :
    (X.param τ).count (b,e) = 2 := by
  rw [H.param e he hu hp τ hτ, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem ha, zero_add]

private theorem full {e : ℕ} (he : d ≤ e) (hu : e ≤ n) (hp : e % 2 = d % 2)
    (ha : (b,e) ∉ X.param σ) {τ : X.Rep} (hτ : G e (atom (X.code σ)) (X.code τ) ≠ 0) :
    (X.jac b e ^ 2) (atom (X.code τ)) = 0 ↔ X.system.deriv b e τ = none := by
  have hm := count H he hu hp ha hτ
  obtain ⟨A⟩ := H.top e he hu hp τ (Multiset.count_pos.mp (by rw [hm]; decide))
  rw [A.none_iff, hm]
  rfl

private theorem follow (l : ℕ) (hu : d + 2*l ≤ n) (τ : X.Rep)
    (hτ : G (d+2*l) (atom (X.code σ)) (X.code τ) ≠ 0) :
    descend Q d l (atom (X.code τ)) =
      (X.system.chain b (d+2*l) l τ).elim 0 (fun j => atom (X.code j)) := by
  induction l generalizing τ with
  | zero => rfl
  | succ l ih =>
    let e := d + 2*(l+1)
    have hd : d < e := by unfold e; omega
    have hp : e % 2 = d % 2 := by unfold e; omega
    have he : e - 2 = d + 2*l := by unfold e; omega
    have ha := H.absent e hd hu hp
    rw [descend, Module.End.mul_apply]
    erw [X.system.chain_succ b e l τ]
    cases h : X.system.deriv b e τ with
    | none =>
      have hz := (full H hd.le hu hp ha hτ).mpr h
      rw [H.divided e hd hu hp] at hz
      have hzero := cancel (y := 0) (hz.trans (smul_zero _).symm)
      rw [hzero, map_zero]
      rfl
    | some j =>
      have hs := (X.single_eq_some_iff b e τ ((X.param τ).count (b,e)) j).mp h
      rw [count H hd.le hu hp ha hτ, JacquetSpectrum.power, H.divided e hd hu hp] at hs
      have hj : Q e (atom (X.code τ)) = atom (X.code j) := by
        apply cancel
        simpa only [atom, Finsupp.smul_single, smul_eq_mul, mul_one,
          show Nat.factorial 2 = 2 by decide] using hs
      have hm := support (Q e) hτ (X.code j)
      rw [hj, shrink H e hd hu hp _ (H.reduced e hd hu hp), he, atom,
        Finsupp.single_eq_same] at hm
      rw [hj, Option.bind_some, he]
      exact ih (by omega) j (by omega)
end MixedGap
open MixedGap

/-- The same product acts on induced segments, the standard module, and
its tempered labels. -/
theorem mixedGap : MixedGapStatement.{w,v,a,i,o,r} := by
  intro W X b n d G Q L σ T hd hn hp H
  let l := (n-d)/2
  have he : d + 2*l = n := by unfold l; omega
  have hσ := transport H l he.le (X.code σ) H.reduced
  have hT := transport H l he.le T H.mixed
  have hτ := follow H l he.le
  rw [he] at hσ hT hτ
  constructor
  · intro ha
    exact ⟨hσ,hT,fun τ _ => through H l he.le _, hτ,
      fun τ ht => full H le_rfl hn rfl ha ht⟩
  · intro τ η ht hη hne hz
    have h := support (descend Q d l) hη
    rw [through H l he.le, hτ τ ht, hz, Option.elim_none, map_zero] at h
    exact hne (le_antisymm h zero_le)

end Langlands.Endoscopy.CoTempered
