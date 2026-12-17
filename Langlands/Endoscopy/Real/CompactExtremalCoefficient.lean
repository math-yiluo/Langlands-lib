import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Extremal Fourier coefficients after clearing the compact singular set -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.CompactExtremal

abbrev Weight (n : ℕ) := Fin n → ℤ
abbrev Root (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The first copy is distinguished. The remaining `L` copies give a power of
    the common multiplier vanishing at collisions of squares. -/
abbrev Slot (n L : ℕ) := Fin (L+1) × Root n

variable {n L : ℕ}

def rho (n : ℕ) : Weight n := fun i => (n : ℤ) - 1 - i.val

/-- Dominance in dual form, testing against the closed dominant chamber. -/
def Dominates (k m : Weight n) : Prop :=
  ∀ w : Weight n, Antitone w → ∑ i, w i * m i ≤ ∑ i, w i * k i

/-- A sufficient gap, independent of the central twist. -/
def gap (n L : ℕ) : ℤ := 4 * (Fintype.card (Slot n L) : ℤ)

def Separated (m : Weight n) (L : ℕ) : Prop :=
  ∀ ⦃i j⦄, i < j → m j + gap n L < m i

/-- Select the linear first factor on the geometric side, quadratic otherwise. -/
def degree (linear : Bool) (a : Slot n L) : ℤ :=
  if linear ∧ a.1 = 0 then 1 else 2

def step (linear : Bool) (a : Slot n L) : Weight n := fun i =>
  (if i = a.2.val.1 then degree linear a else 0) -
  (if i = a.2.val.2 then degree linear a else 0)

def shift (linear : Bool) (s : Finset (Slot n L)) : Weight n :=
  fun i => ∑ a ∈ s, step linear a i

/-- Frequency `v` in the sum of `a k` times the alternant of `k+u`.
    The permutation recovers `k`, so no sum over an infinite lattice occurs. -/
def altCoeff (a : Weight n → ℂ) (u v : Weight n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * a ((v ∘ σ) - u)

/-- Multiply by the `L+1` copies of the binomials using the subset expansion. -/
def clearedCoeff (linear : Bool) (L : ℕ) (a : Weight n → ℂ) (u v : Weight n) : ℂ :=
  ∑ s : Finset (Slot n L), (-1 : ℂ) ^ s.card * altCoeff a u (v - shift linear s)

def spectralCoeff (L : ℕ) (a : Weight n → ℂ) (v : Weight n) : ℂ :=
  clearedCoeff false L a (rho n) v

def geometricCoeff (L : ℕ) (m v : Weight n) : ℂ :=
  clearedCoeff true L (fun k => if k = m then 1 else 0) 0 (v - rho n)

lemma rho_strictAnti (n : ℕ) : StrictAnti (rho n) := by
  intro i j hij
  unfold rho
  omega

lemma Separated.strictAnti {m : Weight n} (h : Separated m L) : StrictAnti m := by
  intro i j hij
  have he := h hij
  unfold gap at he
  omega

private lemma bounds (b : Bool) (s : Finset (Slot n L)) (i : Fin n) :
    -(2 * (Fintype.card (Slot n L) : ℤ)) ≤ shift b s i ∧
    shift b s i ≤ 2 * (Fintype.card (Slot n L) : ℤ) := by
  have ht (a : Slot n L) : -2 ≤ step b a i ∧ step b a i ≤ 2 := by
    unfold step degree
    split_ifs <;> omega
  have hlo := Finset.sum_le_sum (s := s) (fun a _ => (ht a).1)
  have hhi := Finset.sum_le_sum (s := s) (fun a _ => (ht a).2)
  simp only [Finset.sum_const, nsmul_eq_mul] at hlo hhi
  have := Finset.card_le_univ s
  unfold shift
  omega

private lemma positive (b : Bool) (s : Finset (Slot n L)) (hs : s.Nonempty) :
    0 < ∑ i, rho n i * shift b s i := by
  simp only [shift, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_pos (fun a _ => ?_) hs
  simp only [step, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact sub_pos.mpr <| mul_lt_mul_of_pos_right (rho_strictAnti n a.2.property)
    (by unfold degree; split <;> decide)

/-- An extremal frequency forces the identity permutation, the empty subset
    and the inducing weight. This uses no character or transfer assumption. -/
theorem isolate {m k u : Weight n} (h : Separated m L) (hu : Antitone u)
    (hk : StrictAnti (k + u)) (hd : Dominates k m) (b : Bool)
    (s : Finset (Slot n L)) (σ : Equiv.Perm (Fin n))
    (he : (m + u - shift b s) ∘ σ = k + u) :
    σ = 1 ∧ s = ∅ ∧ k = m := by
  have hv : StrictAnti (m + u - shift b s) := by
    intro i j hij
    have hi := (bounds b s i).2
    have hj := (bounds b s j).1
    have hm := h hij
    have := hu hij.le
    simp only [Pi.sub_apply, Pi.add_apply]
    unfold gap at hm
    omega
  have hσ : StrictMono σ := by
    intro i j hij
    rw [← he] at hk
    exact hv.lt_iff_gt.mp (hk hij)
  have hid : σ = 1 := Equiv.ext (fun i => congrFun hσ.eq_id i)
  subst σ
  change m + u - shift b s = k + u at he
  have hkm : k = m - shift b s := by
    funext i
    have := congrFun he i
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    omega
  subst k
  have hs : s = ∅ := by
    by_contra hs
    have he' := hd (rho n) (rho_strictAnti n).antitone
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at he'
    have := positive b s (Finset.nonempty_iff_ne_empty.mpr hs)
    omega
  subst s
  exact ⟨rfl, rfl, by ext; simp [shift]⟩

private lemma extract {m u : Weight n} (h : Separated m L) (hu : Antitone u)
    (a : Weight n → ℂ) (ha : ∀ k, a k ≠ 0 → StrictAnti (k + u) ∧ Dominates k m)
    (b : Bool) : clearedCoeff b L a u (m + u) = a m := by
  have hn (s : Finset (Slot n L)) (σ : Equiv.Perm (Fin n))
      (hne : a (((m + u - shift b s) ∘ σ) - u) ≠ 0) : σ = 1 ∧ s = ∅ := by
    obtain ⟨hk, hd⟩ := ha _ hne
    obtain ⟨h₁, h₂, _⟩ := isolate h hu hk hd b s σ (sub_add_cancel _ _).symm
    exact ⟨h₁, h₂⟩
  unfold clearedCoeff altCoeff
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · have hz : shift b (∅ : Finset (Slot n L)) = 0 := by ext; simp [shift]
      simp [hz]
    · intro σ _ hσ
      exact mul_eq_zero_of_right _ <| by_contra fun hne => hσ (hn _ σ hne).1
  · intro s _ hs
    refine mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun σ _ => ?_
    exact mul_eq_zero_of_right _ <| by_contra fun hne => hs (hn s σ hne).2

/-- The compact induction support needed for extraction. -/
def Supported (m : Weight n) (a : Weight n → ℂ) : Prop :=
  ∀ k, a k ≠ 0 → Antitone k ∧ Dominates k m

/-- The two evaluations are independent. The geometric expression has the
    constant phase removed. -/
theorem coefficients {m : Weight n} (h : Separated m L) (a : Weight n → ℂ)
    (ha : Supported m a) :
    spectralCoeff L a (m + rho n) = a m ∧ geometricCoeff L m (m + rho n) = 1 := by
  constructor
  · apply extract h (rho_strictAnti n).antitone
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := ha k hk
    exact ⟨fun i j hij => add_lt_add_of_le_of_lt (hk₁ hij.le) (rho_strictAnti n hij), hk₂⟩
  · let a₀ : Weight n → ℂ := fun k => if k = m then 1 else 0
    have h₀ : ∀ k, a₀ k ≠ 0 → StrictAnti (k + 0) ∧ Dominates k m := by
      intro k hk
      have : k = m := by by_contra he; simp [a₀, he] at hk
      subst k
      exact ⟨by simpa using h.strictAnti, fun _ _ => le_rfl⟩
    simpa [geometricCoeff, a₀] using extract h (u := 0) (fun _ _ _ => le_rfl) a₀ h₀ true

end Langlands.Endoscopy.Real.CompactExtremal
