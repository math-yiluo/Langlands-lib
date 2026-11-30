import Langlands.Correspondence.Laumon.KummerConstantMap
import Langlands.Correspondence.Laumon.Completion

/-!
# Lifting automorphisms of the end field to the Laurent series field of a Kummer extension

Let `k ⊆ k'` be a finite separable extension of fields and `n ≥ 1` an integer invertible in `k'`.
The end field `K = endField k`, the separable closure of `k(t)` in `k((t))`, maps to the Laurent
series field `Λ = k'((u))` by `endKummerMap k k' n` (constants to constants, `t ↦ u ^ n`). This
module states that an automorphism of an algebraic closure of `K` that fixes the constants `k'`
and the root `u` of `t`, as seen through an embedding `ψ` of algebraic closures over
`endKummerMap`, is induced through `ψ` by an automorphism of an algebraic closure of `Λ` over `Λ`
(`LaurentKummerGaloisLiftStatement`). In terms of Galois groups: the absolute Galois group of
`k'((u))` maps onto the subgroup of the absolute Galois group of `K` fixing `k'` and `u`.

The statement is the form, for the henselian end field, of the passage from coverings of
`Spec K((T⁻¹))` to coverings of `Spec K'((T'⁻¹))` in the proof of Katz (1986), Main Theorem
(1.4.1), p. 77. The module states it and does not prove it.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

/-- **Lifting automorphisms along a Kummer and constant extension of the end field.** Let `k'`
be a finite separable extension of a field `k`, `n ≥ 1` an integer that is not zero in `k'`, and
`ψ` a ring homomorphism from the algebraic closure of `endGenericClosure k` to the algebraic
closure of `LaurentSeries k'` extending `endKummerMap k k' n`. Let `τ` be a ring automorphism of
the algebraic closure of `endGenericClosure k` that fixes the image of `endField k`, every
element whose image under `ψ` is a constant series `HahnSeries.C c`, `c : k'`, and every element
whose image under `ψ` is the variable `HahnSeries.single 1 1`. Then there is a ring automorphism
`α` of the algebraic closure of `LaurentSeries k'` that fixes the image of `LaurentSeries k'` and
satisfies `α (ψ x) = ψ (τ x)` for every `x`. -/
def LaurentKummerGaloisLiftStatement : Prop :=
  ∀ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [Module.Finite k k']
    [Algebra.IsSeparable k k'] (n : ℕ) [NeZero n], (n : k') ≠ 0 →
    ∀ (ψ : AlgebraicClosure (endGenericClosure k) →+* AlgebraicClosure (LaurentSeries k')),
      (∀ a : endField k,
        ψ (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) =
          algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
            (endKummerMap k k' n a)) →
      ∀ τ : AlgebraicClosure (endGenericClosure k) ≃+* AlgebraicClosure (endGenericClosure k),
        (∀ a : endField k,
          τ (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) =
            algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) a) →
        (∀ (x : AlgebraicClosure (endGenericClosure k)) (c : k'),
          ψ x = algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
            (HahnSeries.C c) → τ x = x) →
        (∀ x : AlgebraicClosure (endGenericClosure k),
          ψ x = algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
            (HahnSeries.single 1 1) → τ x = x) →
        ∃ α : AlgebraicClosure (LaurentSeries k') ≃+* AlgebraicClosure (LaurentSeries k'),
          (∀ y : LaurentSeries k',
            α (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')) y) =
              algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')) y) ∧
          ∀ x, α (ψ x) = ψ (τ x)

end Langlands.Henniart.Laumon
