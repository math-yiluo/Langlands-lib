import Langlands.Shimura.PEL.HarrisEllipticWeylAlternants
import Mathlib.LinearAlgebra.Vandermonde

/-! # The Weyl denominator on Harris diagonal tuples -/

noncomputable section

open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

variable {I R : Type*} [Fintype I] [CommRing R] {n : ℕ}

local notation "W" => (I → Equiv.Perm (Fin n))

/-- The product of type-A Weyl denominators with the integral shift
`(n - 1, n - 2, …, 0)`. -/
def harrisWeylDenominator (x : I → Fin n → R) : R :=
  ∏ τ, (Matrix.projVandermonde (fun _ => 1) (x τ)).det

theorem harrisWeylDenominator_eq_prod (x : I → Fin n → R) :
    harrisWeylDenominator x = ∏ τ, ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x τ i - x τ j) := by
  simp [harrisWeylDenominator, Matrix.det_projVandermonde]

theorem harrisWeylDenominator_ne_zero [IsDomain R] {x : I → Fin n → R}
    (hx : ∀ τ, Function.Injective (x τ)) :
    harrisWeylDenominator x ≠ 0 := by
  rw [harrisWeylDenominator_eq_prod]
  refine Finset.prod_ne_zero_iff.mpr fun τ _ => Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact fun hij => (Finset.mem_Ioi.mp hj).ne (hx τ hij)

theorem harrisWeylDenominator_perm (x : I → Fin n → R) (p : W) :
    harrisWeylDenominator (fun τ j => x τ (p τ j)) =
      harrisWeylSign R p * harrisWeylDenominator x := by
  unfold harrisWeylDenominator harrisWeylSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro τ _
  change (Matrix.projVandermonde ((fun _ => (1 : R)) ∘ p τ) (x τ ∘ p τ)).det = _
  rw [Matrix.projVandermonde_comp, Matrix.det_permute]

/-- The signed sum of the pullbacks of `f` over the full permutation group. -/
def harrisFullWeylAlternant (f : (I → Fin n → R) → R) (x : I → Fin n → R) : R :=
  ∑ p : W, harrisWeylSign R p * f (fun τ j => x τ ((p τ).symm j))

theorem harrisWeylDenominator_eq_alternant (x : I → Fin n → R) :
    harrisWeylDenominator x =
      harrisFullWeylAlternant (fun y => ∏ τ, ∏ j : Fin n, y τ j ^ j.rev.val) x := by
  simp_rw [harrisWeylDenominator, Matrix.det_apply', Matrix.projVandermonde_apply, one_pow, one_mul]
  rw [Fintype.prod_sum, harrisFullWeylAlternant]
  refine Fintype.sum_equiv (Equiv.inv W) _ _ fun p => ?_
  simp [harrisWeylSign, Equiv.inv_apply, Pi.inv_apply, Equiv.Perm.inv_def,
    Finset.prod_mul_distrib]

variable (d : I) (hn : 0 < n)

/-- The signed sum of the pullbacks of `f` over the signature subgroup. -/
def harrisSignatureWeylAlternant (f : (I → Fin n → R) → R) (x : I → Fin n → R) : R :=
  ∑ k : harrisSignatureWeylSubgroup d hn,
    harrisWeylSign R k.val * f (fun τ j => x τ ((k.val τ).symm j))

theorem harrisWeylSign_mul_self (p : W) :
    harrisWeylSign R p * harrisWeylSign R p = 1 := by
  unfold harrisWeylSign
  rw [← Finset.prod_mul_distrib]
  simp only [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, Finset.prod_const_one]

/-- Permuting the argument of a function before full alternation multiplies
the alternant by the sign of that permutation. -/
theorem harrisFullWeylAlternant_pullback
    (f : (I → Fin n → R) → R) (x : I → Fin n → R) (e : W) :
    harrisFullWeylAlternant (fun y => f (fun τ j => y τ ((e τ).symm j))) x =
      harrisWeylSign R e * harrisFullWeylAlternant f x := by
  rw [harrisFullWeylAlternant, harrisFullWeylAlternant, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun p => ?_
  let y := fun τ j => x τ ((p τ).symm ((e τ).symm j))
  change harrisWeylSign R p * f y =
    harrisWeylSign R e * (harrisWeylSign R (e * p) * f y)
  rw [harrisWeylSign_mul]
  symm
  calc
    _ = (harrisWeylSign R e * harrisWeylSign R e) * (harrisWeylSign R p * f y) := by ac_rfl
    _ = _ := by rw [harrisWeylSign_mul_self, one_mul]

variable {K : Type*} [Field K]

/-- The sum of the signature alternants divided by the Weyl denominator
at the respective diagonal orders is the full Weyl alternant divided by
the Weyl denominator at the original order. -/
def HarrisEllipticWeylQuotientSumStatement (K : Type*) [Field K] : Prop :=
  ∀ (x : I → Fin n → K) (f : (I → Fin n → K) → K),
    (∑ i, let y := fun τ j => x τ (harrisWeylTransposition d hn i τ j)
      harrisSignatureWeylAlternant d hn f y / harrisWeylDenominator y) =
    harrisFullWeylAlternant f x / harrisWeylDenominator x

theorem harrisEllipticWeylQuotientSum : HarrisEllipticWeylQuotientSumStatement d hn K := by
  intro x f
  calc
    _ = ∑ i, (harrisWeylSign K (harrisWeylTransposition d hn i) *
          harrisSignatureWeylAlternant d hn f
            (fun τ j => x τ (harrisWeylTransposition d hn i τ j))) /
            harrisWeylDenominator x := by
      apply Finset.sum_congr rfl
      intro i _
      have hs := harrisWeylSign_mul_self (R := K) (harrisWeylTransposition d hn i)
      dsimp only
      rw [harrisWeylDenominator_perm, div_eq_mul_inv, mul_inv_rev,
        inv_eq_of_mul_eq_one_right hs, div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      unfold harrisSignatureWeylAlternant harrisFullWeylAlternant
      rw [harrisEllipticWeylAlternants_diagonal]

end Langlands.Shimura.KottwitzReal
