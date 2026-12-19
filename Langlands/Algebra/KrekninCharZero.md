# Automorphisms of finite order with central fixed vectors, in characteristic zero

The module `Langlands.Algebra.KrekninCharZero` removes the root-of-unity hypothesis from
Kreknin's theorem in [`KrekninSolvable`](KrekninSolvable.md) when the characteristic is zero.
It then derives the consequence for reductive Lie algebras. All declarations are in the
namespace `Langlands.Algebra.Kreknin`. Here `F` is a field and `L` a Lie algebra over `F`.

## Main results

```lean
theorem isSolvable_of_pow_eq_one [CharZero F] (σ : L →ₗ⁅F⁆ L) {n : ℕ} (hn : 0 < n)
    (hσ : σ.toLinearMap ^ n = 1) (hfix : ∀ x, σ x = x → ∀ y : L, ⁅x, y⁆ = 0) :
    IsSolvable L

theorem isLieAbelian_of_pow_eq_one [CharZero F] [HasCentralRadical F L] (σ : L →ₗ⁅F⁆ L)
    {n : ℕ} (hn : 0 < n) (hσ : σ.toLinearMap ^ n = 1)
    (hfix : ∀ x, σ x = x → ∀ y : L, ⁅x, y⁆ = 0) : IsLieAbelian L
```

`isSolvable_of_pow_eq_one`: over a field of characteristic zero, a Lie algebra with an
endomorphism `σ` such that `σ ^ n = 1` for some `n > 0`, all of whose fixed vectors are
central, is solvable. This is Kreknin's theorem (V. A. Kreknin, Dokl. Akad. Nauk SSSR 150
(1963), 467–469), with "no nonzero fixed vectors" weakened to "central fixed vectors".

`isLieAbelian_of_pow_eq_one` adds the hypothesis `HasCentralRadical F L` (Mathlib's
`LieAlgebra.HasCentralRadical`: the radical of `L` is its centre. For finite-dimensional Lie
algebras in characteristic zero, these are the reductive ones). Under it, `L` is abelian.

## Proofs

**Base change.** For a field extension `K` of `F`, `lieHomBaseChange K σ` is the
`K`-linear Lie algebra endomorphism `K ⊗ σ` of `K ⊗[F] L`. Its underlying linear map is
`σ.toLinearMap.baseChange K` (`lieHomBaseChange_toLinearMap`), and its powers act on pure
tensors by `a ⊗ x ↦ a ⊗ σʲ x` (`lieHomBaseChange_pow_tmul`).

**`isSolvable_of_pow_eq_one`.**

1. Let `K` be the algebraic closure of `F`. Since `n ≠ 0` in `F`, `K` contains a primitive
   `n`-th root of unity `ω`.
2. Let `σK = K ⊗ σ`. Then `σK ^ n = 1`, because base change commutes with powers.
3. In `L`, each orbit sum `∑ⱼ σʲ x` is fixed by `σ` (`apply_sum_pow`), hence central. On
   pure tensors, the orbit sums of `σK` are `a ⊗ ∑ⱼ σʲ x`. So, by induction over
   `K ⊗[F] L`, the orbit sums of `σK` are central.
4. The theorem `isSolvable` of `KrekninSolvable` makes `K ⊗[F] L` solvable. Solvability
   descends along field extensions (Mathlib's `LieAlgebra.isSolvable_tensorProduct_iff`).

**`isLieAbelian_of_pow_eq_one`.** `L` is solvable, so its radical is all of `L`
(`radical_eq_top_of_isSolvable`). The radical is the centre (`radical_eq_center`), so the
centre is all of `L` and `L` is abelian (`isLieAbelian_iff_center_eq_top`).
