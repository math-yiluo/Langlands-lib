import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign

/-! # Alternation over the Harris Weyl cosets -/

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {I α : Type*} {n : ℕ} (d : I) (hn : 0 < n)

local notation "W" => (I → Equiv.Perm (Fin n))
local notation "K" => harrisSignatureWeylSubgroup d hn
local notation "j₋" => Fin.mk (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)

/-- The permutation placing coordinate `i` in the negative position at `d`. -/
def harrisWeylTransposition (i : Fin n) : W :=
  fun τ => if τ = d then Equiv.swap j₋ i else 1

@[simp] theorem harrisWeylTransposition_distinguished (i : Fin n) :
    harrisWeylTransposition d hn i d = Equiv.swap j₋ i := by
  simp [harrisWeylTransposition]

@[simp] theorem harrisWeylTransposition_inv (i : Fin n) :
    (harrisWeylTransposition d hn i)⁻¹ = harrisWeylTransposition d hn i := by
  funext τ
  change (harrisWeylTransposition d hn i τ)⁻¹ = harrisWeylTransposition d hn i τ
  by_cases h : τ = d <;> simp [harrisWeylTransposition, h, Equiv.swap_inv]

/-- Every family of permutations has a unique factorization as a
signature-preserving family followed by a distinguished transposition. -/
def harrisWeylCosetDecomposition : Fin n × K ≃ W where
  toFun p := p.2.val * harrisWeylTransposition d hn p.1
  invFun w :=
    ⟨(w d).symm j₋, ⟨w * (harrisWeylTransposition d hn ((w d).symm j₋))⁻¹, by
      rw [harrisWeylTransposition_inv]
      change (w d * harrisWeylTransposition d hn ((w d).symm j₋) d) j₋ = j₋
      rw [Equiv.Perm.mul_apply, harrisWeylTransposition_distinguished, Equiv.swap_apply_left]
      exact (w d).apply_symm_apply j₋⟩⟩
  left_inv := by
    rintro ⟨i, k⟩
    have hi : ((k.val * harrisWeylTransposition d hn i) d).symm j₋ = i := by
      apply (Equiv.symm_apply_eq _).mpr
      symm
      change (k.val d * harrisWeylTransposition d hn i d) i = j₋
      rw [Equiv.Perm.mul_apply, harrisWeylTransposition_distinguished, Equiv.swap_apply_right]
      exact k.property
    refine Prod.ext hi (Subtype.ext ?_)
    change (k.val * harrisWeylTransposition d hn i) *
      (harrisWeylTransposition d hn (((k.val * harrisWeylTransposition d hn i) d).symm j₋))⁻¹ =
      k.val
    rw [hi, mul_inv_cancel_right]
  right_inv w := inv_mul_cancel_right w _

variable (R : Type*) [CommRing R] [Fintype I]

/-- The product of permutation signs over the real places, with values in `R`. -/
def harrisWeylSign (p : W) : R :=
  ∏ τ, ((Equiv.Perm.sign (p τ) : ℤ) : R)

theorem harrisWeylSign_mul (p q : W) :
    harrisWeylSign R (p * q) = harrisWeylSign R p * harrisWeylSign R q := by
  simp [harrisWeylSign, Pi.mul_apply, Finset.prod_mul_distrib]

/-- Alternation over the whole permutation group is the sum of the
signature-subgroup alternants on the right cosets, weighted by the
signs of the distinguished transpositions. -/
def HarrisEllipticWeylAlternantsStatement : Prop :=
  ∀ f : W → R,
    (∑ i, harrisWeylSign R (harrisWeylTransposition d hn i) *
      ∑ k : K, harrisWeylSign R k.val * f (k.val * harrisWeylTransposition d hn i)) =
    ∑ p : W, harrisWeylSign R p * f p

theorem harrisEllipticWeylAlternants : HarrisEllipticWeylAlternantsStatement d hn R := by
  intro f
  calc
    _ = ∑ p : Fin n × K,
        harrisWeylSign R (p.2.val * harrisWeylTransposition d hn p.1) *
          f (p.2.val * harrisWeylTransposition d hn p.1) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [harrisWeylSign_mul, ← mul_assoc,
        mul_comm (harrisWeylSign R (harrisWeylTransposition d hn i))]
    _ = _ := Fintype.sum_equiv (harrisWeylCosetDecomposition d hn) _ _ (fun _ => rfl)

/-- In the pullback action on diagonal tuples, the coset alternants are
evaluated by first placing `i` in the negative position. -/
theorem harrisEllipticWeylAlternants_diagonal
    (x : I → Fin n → α) (f : (I → Fin n → α) → R) :
    (∑ i, harrisWeylSign R (harrisWeylTransposition d hn i) *
      ∑ k : K, harrisWeylSign R k.val *
        f (fun τ j => x τ (harrisWeylTransposition d hn i τ ((k.val τ).symm j)))) =
    ∑ p : W, harrisWeylSign R p * f (fun τ j => x τ ((p τ).symm j)) := by
  refine Eq.trans ?_ (harrisEllipticWeylAlternants d hn R
    (fun p => f (fun τ j => x τ ((p τ).symm j))))
  congr 1
  funext i
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  funext τ j
  change x τ (harrisWeylTransposition d hn i τ ((k.val τ).symm j)) =
    x τ ((harrisWeylTransposition d hn i)⁻¹ τ ((k.val τ).symm j))
  rw [harrisWeylTransposition_inv]

end Langlands.Shimura.KottwitzReal
