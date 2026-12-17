import Langlands.Ngo.GoodCharacteristic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Rat.Cast.Order

/-! # Waldspurger's prime condition for a rank bound -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

/-- The coordinates of a root on the generating family of all coroots. -/
def corootValues {m n : ℕ} (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ))
    (i : Fin m) : Fin m → ℚ :=
  fun j => R.pairing i j

/-- Zero or a rational number of valuation zero at the prime `p`. -/
def ZeroOrPrimeUnit (p : ℕ) (x : ℚ) : Prop :=
  x = 0 ∨ (¬ p ∣ x.num.natAbs) ∧ ¬ p ∣ x.den

/-- The saturation and affine relation tests on a root system, including
nonreduced systems. The Coxeter test applies only to reduced systems. -/
def RootPrimeTests (p : ℕ) {m n : ℕ}
    (R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ)) : Prop :=
  (∀ (a : ℕ) (i : Fin a → Fin m), LinearIndependent ℚ (corootValues R ∘ i) →
    ∀ c : Fin a → ℚ,
      ((∀ j, ∃ z : ℤ, (∑ t, c t * corootValues R (i t) j) = (z : ℚ)) →
        ∀ t, ¬ p ∣ (c t).den) ∧
      ((∃ j, (∑ t, c t • corootValues R (i t)) = corootValues R j) →
        ZeroOrPrimeUnit p (1 - ∑ t, c t))) ∧
  (R.IsReduced → ∀ b : R.Base, 3 * (Ngo.coxeterBound b - 1) < p)

/-- The common prime condition `(P_N)` of *Endoscopie et changement de
caractéristique*, §1.1, for absolute ranks bounded by `N`. -/
def WaldspurgerGood (N p : ℕ) : Prop :=
  p.Prime ∧ N + 2 ≤ p ∧ ∀ m n : ℕ, n ≤ N →
    ∀ R : RootDatum (Fin m) (Fin n → ℤ) (Fin n → ℤ), RootPrimeTests p R

theorem WaldspurgerGood.mono {M N p : ℕ} (h : WaldspurgerGood N p) (hle : M ≤ N) :
    WaldspurgerGood M p :=
  ⟨h.1, (Nat.add_le_add_right hle 2).trans h.2.1,
    fun m n hn => h.2.2 m n (hn.trans hle)⟩

/-- At a fixed rank only finitely many primes are excluded. -/
def WaldspurgerGoodEventualStatement : Prop :=
  ∀ N : ℕ, ∃ C : ℕ, ∀ p : ℕ, p.Prime → C < p → WaldspurgerGood N p

end Langlands.Endoscopy.Weighted
