import Langlands.KTheory.HilbertNormResidue

/-!
# The bimultiplicative arithmetic Hilbert pairing and its norm kernel

For a nonarchimedean local field `F` containing a primitive `n`-th root of
unity, `hilbertNormResiduePairing hζ : Fˣ →* Fˣ →* rootsOfUnity n F` sends
`a` to the character `b ↦ hilbertNormResidue hζ a b`. The value at `a` and `b`
is `hilbertNormResidue hζ a b` (`hilbertNormResiduePairing_apply`).

The symbol is `1` exactly when `a` is a norm from the radical splitting field
of `X ^ n - C b` (`hilbertNormResidue_eq_one_iff_mem_normSubgroup`), so the
kernel of `a ↦ (a, b)` is that norm subgroup
(`ker_hilbertNormResiduePairing_flip`).

Multiplicativity in `a` comes from the arithmetic Artin map and the Kummer
character being homomorphisms. Multiplicativity in `b` compares the radicals of
`b`, `c` and `b * c` in the compositum of the radical fields of `b` and `c`.
The kernel is identified by restricting to the radical field of `b`, on whose
Galois group the Kummer character is faithful.

This is the pairing of Milnor, *Introduction to Algebraic K-Theory* (1971),
§15, Remark 15.10, printed p. 152
(`milnor-1971-introduction-algebraic-k-theory`).
-/

noncomputable section

namespace Langlands.KTheory

open Polynomial
open Langlands.ClassFieldTheory.Local.Artin Langlands.ClassFieldTheory.Local.KummerNorm

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

/-- The symbol is multiplicative in its first argument, the argument of the
arithmetic Artin map. -/
theorem hilbertNormResidue_mul_left (hζ : (primitiveRoots n F).Nonempty) (a a' b : Fˣ) :
    hilbertNormResidue hζ (a * a') b =
      hilbertNormResidue hζ a b * hilbertNormResidue hζ a' b := by
  simp only [hilbertNormResidue, map_mul]

/-- The symbol is multiplicative in its second argument, the radicand. The
three radicals are compared in the compositum of the radical fields of `b`
and `c`. -/
theorem hilbertNormResidue_mul_right (hζ : (primitiveRoots n F).Nonempty) (a b c : Fˣ) :
    hilbertNormResidue hζ a (b * c) =
      hilbertNormResidue hζ a b * hilbertNormResidue hζ a c := by
  have : IsAbelianGalois F (radicalField F n (b : F)) := isAbelianGalois_radicalField hζ b
  have : IsAbelianGalois F (radicalField F n (c : F)) := isAbelianGalois_radicalField hζ c
  have hb := rootOfSplitsXPowSubC_pow (n := n) (b : F) (radicalField F n (b : F))
  have hc := rootOfSplitsXPowSubC_pow (n := n) (c : F) (radicalField F n (c : F))
  let ιb := IntermediateField.inclusion
    (le_sup_left : radicalField F n (b : F) ≤ radicalField F n (b : F) ⊔ radicalField F n (c : F))
  let ιc := IntermediateField.inclusion
    (le_sup_right : radicalField F n (c : F) ≤ radicalField F n (b : F) ⊔ radicalField F n (c : F))
  let β := ιb (rootOfSplitsXPowSubC (NeZero.pos n) (b : F) (radicalField F n (b : F)))
  let γ := ιc (rootOfSplitsXPowSubC (NeZero.pos n) (c : F) (radicalField F n (c : F)))
  have hβ : β ^ n = algebraMap F _ (b : F) := by
    rw [← map_pow, hb, AlgHom.commutes]
  have hγ : γ ^ n = algebraMap F _ (c : F) := by
    rw [← map_pow, hc, AlgHom.commutes]
  have hβγ : (β * γ) ^ n = algebraMap F _ ((b * c : Fˣ) : F) := by
    rw [mul_pow, hβ, hγ, Units.val_mul, map_mul]
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap F (radicalField F n (b : F) ⊔ radicalField F n (c : F) :
    IntermediateField F (AlgebraicClosure F))).injective
  rw [algebraMap_hilbertNormResidue hζ a hβγ, Subgroup.coe_mul, Units.val_mul,
    map_mul (algebraMap F _), algebraMap_hilbertNormResidue hζ a hβ,
    algebraMap_hilbertNormResidue hζ a hγ, map_mul (arithmeticFiniteArtin F _ a),
    mul_div_mul_comm]

/-- The arithmetic Hilbert symbol as a bimultiplicative pairing: `a` goes to the
character `b ↦ hilbertNormResidue hζ a b` of `Fˣ` with values in `rootsOfUnity n F`. -/
def hilbertNormResiduePairing (hζ : (primitiveRoots n F).Nonempty) :
    Fˣ →* Fˣ →* rootsOfUnity n F :=
  MonoidHom.mk'
    (fun a => MonoidHom.mk' (fun b => hilbertNormResidue hζ a b)
      (hilbertNormResidue_mul_right hζ a))
    (fun a a' => MonoidHom.ext fun b => hilbertNormResidue_mul_left hζ a a' b)

/-- The pairing evaluates to the arithmetic Hilbert symbol on every pair of units. -/
@[simp]
theorem hilbertNormResiduePairing_apply (hζ : (primitiveRoots n F).Nonempty) (a b : Fˣ) :
    hilbertNormResiduePairing hζ a b = hilbertNormResidue hζ a b :=
  rfl

/-- The symbol is trivial when the first argument is `1`. -/
@[simp]
theorem hilbertNormResidue_one_left (hζ : (primitiveRoots n F).Nonempty) (b : Fˣ) :
    hilbertNormResidue hζ 1 b = 1 := by
  simpa only [hilbertNormResiduePairing_apply, MonoidHom.one_apply] using
    DFunLike.congr_fun (map_one (hilbertNormResiduePairing hζ)) b

/-- The symbol is trivial when the second argument is `1`. -/
@[simp]
theorem hilbertNormResidue_one_right (hζ : (primitiveRoots n F).Nonempty) (a : Fˣ) :
    hilbertNormResidue hζ a 1 = 1 := by
  simpa only [hilbertNormResiduePairing_apply] using map_one (hilbertNormResiduePairing hζ a)

/-- The symbol is trivial when the second argument is an `n`-th power, since its
values are `n`-th roots of unity. -/
theorem hilbertNormResidue_pow_right_self (hζ : (primitiveRoots n F).Nonempty) (a c : Fˣ) :
    hilbertNormResidue hζ a (c ^ n) = 1 := by
  rw [← hilbertNormResiduePairing_apply, map_pow, hilbertNormResiduePairing_apply]
  exact Subtype.ext ((mem_rootsOfUnity n _).mp (hilbertNormResidue hζ a c).2)

/-- The symbol `(a, b)` is trivial exactly when `a` is a norm from the radical
splitting field of `X ^ n - C b`. This includes reducible binomials and the
case of degree one. -/
theorem hilbertNormResidue_eq_one_iff_mem_normSubgroup (hζ : (primitiveRoots n F).Nonempty)
    (a b : Fˣ) :
    hilbertNormResidue hζ a b = 1 ↔
      a ∈ Langlands.LocalClassField.normSubgroup F (radicalField F n (b : F)) := by
  have : IsAbelianGalois F (radicalField F n (b : F)) := isAbelianGalois_radicalField hζ b
  have hρ := rootOfSplitsXPowSubC_pow (n := n) (b : F) (radicalField F n (b : F))
  rw [← arithmeticFiniteArtin_eq_one_iff, hilbertNormResidue_eq_kummerCharacter hζ a hρ]
  exact (kummerCharacter_injective hζ hρ).eq_iff' (map_one _)

/-- The kernel of the pairing in its first variable at `b` is the norm subgroup
of the radical splitting field of `X ^ n - C b`. -/
theorem ker_hilbertNormResiduePairing_flip (hζ : (primitiveRoots n F).Nonempty) (b : Fˣ) :
    ((hilbertNormResiduePairing hζ).flip b).ker =
      Langlands.LocalClassField.normSubgroup F (radicalField F n (b : F)) := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.flip_apply, hilbertNormResiduePairing_apply,
    hilbertNormResidue_eq_one_iff_mem_normSubgroup]

/-- In the degree-one case of an `n`-th power `c ^ n`, every unit is a norm from
the radical splitting field of `X ^ n - C (c ^ n)`. -/
theorem normSubgroup_radicalField_pow_self_eq_top (hζ : (primitiveRoots n F).Nonempty)
    (c : Fˣ) :
    Langlands.LocalClassField.normSubgroup F (radicalField F n ((c ^ n : Fˣ) : F)) = ⊤ := by
  ext a
  simp only [Subgroup.mem_top, iff_true]
  exact (hilbertNormResidue_eq_one_iff_mem_normSubgroup hζ a (c ^ n)).mp
    (hilbertNormResidue_pow_right_self hζ a c)

end Langlands.KTheory
