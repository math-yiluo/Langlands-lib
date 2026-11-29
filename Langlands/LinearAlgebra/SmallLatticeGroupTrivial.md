# Finite groups without small-index subgroups acting on lattices of rank at most four

Module: `Langlands.LinearAlgebra.SmallLatticeGroupTrivial`
(namespace `Langlands.LinearAlgebra.SmallLattice`).

The module states and proves `SmallLatticeGroupTrivialStatement` (theorem
`smallLatticeGroupTrivial`): a finite group with no proper subgroup of index at most `4`
acts trivially on a free `ℤ`-module of rank at most `3`, and on one of rank `4` as soon as
the action preserves a suitable intermediate sublattice. It imports only Mathlib.

## The statement

```lean
def SmallLatticeGroupTrivialStatement : Prop :=
  ∀ (Γ : Type u) (Q : Type v) [Group Γ] [Finite Γ] [AddCommGroup Q] [Module.Free ℤ Q]
    [Module.Finite ℤ Q] [DistribMulAction Γ Q],
    (∀ H : Subgroup Γ, H.index ≤ 4 → H = ⊤) →
    (Module.finrank ℤ Q ≤ 3 ∨ (Module.finrank ℤ Q ≤ 4 ∧ ∃ K : Submodule ℤ Q,
      (∀ (g : Γ), ∀ x ∈ K, g • x ∈ K) ∧ (∀ x : Q, (2 : ℤ) • x ∈ K) ∧
        (∃ x ∈ K, ∀ z : Q, x ≠ (2 : ℤ) • z) ∧ K ≠ ⊤)) →
    ∀ (g : Γ) (x : Q), g • x = x
```

Let `Γ` be a finite group acting additively on a finitely generated free abelian group `Q`.
Assume that every subgroup of `Γ` of index at most `4` is `Γ` itself (`Subgroup.index` is
`0` for a subgroup of infinite index, which cannot occur here, and positive otherwise).
Assume either that `Q` has rank at most `3`, or that `Q` has rank at most `4` and there is
a subgroup `K` of `Q`, stable under `Γ`, with `2Q ⊆ K`, `K ≠ Q`, and containing an element
that is not in `2Q`. Then every element of `Γ` fixes every element of `Q`.

The action is not assumed faithful. The hypothesis on `K` cannot be dropped in rank `4`:
the alternating group `A₅` has no proper subgroup of index at most `4` and acts
nontrivially on the root lattice of type `A₄`.

## Mathematical origin

The statement is an auxiliary result of the formalization, not taken from a source. It is
intended for Galois groups acting on root lattices: in Section 6.8 of Platonov–Rapinchuk
(printed p. 393), the field `E` has no extension of degree at most `4`, so the image `Γ` of
its Galois group in the automorphism group of the root lattice of a maximal torus has no
proper subgroup of index at most `4`, and the book concludes that an anisotropic simple
group of small rank over `E` is of type `A₄`. For a group of rank at most `3`, or of rank
`4` whose root lattice has a `Γ`-stable sublattice strictly between `2Q` and `Q` in the
sense above, the statement shows that `Γ` acts trivially on the root lattice, so that the
torus is split.

## Proof

Throughout, "`(NE)`" is the hypothesis that `Γ` has no proper subgroup of index at
most `4`.

### Finite modules (`section Finite`)

For a subgroup `W` of an abelian group `A` stable under `Γ`, `quotientAction` and
`subAction` are the induced actions on `A ⧸ W` and on `W`.

1. `smul_eq_of_ncard_orbit_le`: under (NE), an element whose orbit has at most `4`
   elements is fixed, because its stabilizer has index the size of the orbit
   (`MulAction.index_stabilizer`).
2. `smul_eq_of_card_le_four`: under (NE), a module with at most `4` elements is fixed
   pointwise, since the orbit of a nonzero element avoids `0` and so has at most `3`
   elements (step 1).
3. `exists_fixed_or_seven_dvd`: for finite `Γ` satisfying (NE), on a module with `8`
   elements, either some nonzero element is fixed or `7` divides the order of `Γ`.
   Otherwise an orbit of a nonzero element has size `5` or `6` (it divides the order of
   `Γ` and is not `7`), and a second orbit in the complement has at most `2` elements, so
   it is a fixed point.
4. `sq_smul_eq_of_card_le_eight`: for finite `Γ` satisfying (NE), if `7` does not divide
   the order of `Γ`, then on a `2`-torsion module with at most `8` elements every `g`
   satisfies `g • g • x = x`. The order is a power of `2` (`card_eq_two_pow`); for order
   `8` take a fixed nonzero `a` (step 3) and `W = ℤa`: `Γ` acts trivially on `W` and on
   `A ⧸ W` (at most `4` elements, step 2), so `g • x - x ∈ W` is fixed by `g` and
   `g • g • x = x + 2 (g • x - x) = x`.
5. `pow_four_smul_eq_of_stable`: for finite `Γ` satisfying (NE), if `7` does not divide
   the order of `Γ`, then on a `2`-torsion module `A` with at most `16` elements and a
   stable subgroup `W` different from `0` and from `A`, every `g` satisfies `g⁴ • x = x`.
   Both `W` and `A ⧸ W` have at least `2` and hence at most `8` elements, and both are
   `2`-torsion modules for the same group `Γ`, so step 4 (which needs both (NE) and the
   condition on `7`) shows that `g²` acts trivially on `W` and on `A ⧸ W`; then
   `g² • x - x ∈ W` is fixed by `g²` and `g⁴ • x = x + 2 (g² • x - x) = x`. The condition
   on `7` cannot be dropped: the group `𝔽₈ˣ` of order `7` satisfies (NE) and acts on
   `𝔽₂ ⊕ 𝔽₈`, trivially on the first summand and by multiplication on the second, with
   the stable subgroup `𝔽₂ ⊕ 0`, and a generator `g` has `g⁴ ≠ 1` on the second summand.

### Lattices (`section Lattice`)

`multiples Q n` is the subgroup `nQ`, and Mathlib's `ModN Q n` is the quotient `Q ⧸ nQ`,
with `n ^ rank Q` elements (`ModN.natCard_eq`).

6. `smul_eq_of_congr` (Minkowski's lemma): if `Q` is free, `n ≥ 2`, `g ^ m = 1` with `m`
   prime to `n`, and `g • x - x ∈ nQ` for all `x`, then `g` acts trivially. By
   `exists_smul_sub_eq_pow_smul`, `g • x - x ∈ n^k Q` for all `k`: if `g • x - x = n^k z`,
   then summing `g^i • (g • x - x)` over `i < m` telescopes to `g^m • x - x = 0`, so
   `Σ_{i<m} g^i • z = 0`; since each `g^i • z - z ∈ nQ` (`pow_smul_sub_mem`), `m z ∈ nQ`,
   and `z ∈ nQ` because `m` and `n` are coprime. An element of a free module divisible by
   all powers of `n` is zero (`eq_zero_of_forall_pow_dvd`, in coordinates).
7. `smul_eq_of_pow_seven`: if `Q` has rank `r ≤ 4` and `g^7 = 1`, then `g` acts trivially.
   The cyclic group generated by `g` is a `7`-group acting on `Q ⧸ 3Q`, so the number
   `3^f` of its fixed points is congruent to `3^r` modulo `7`
   (`IsPGroup.card_modEq_card_fixedPoints`); for `f ≤ r ≤ 4` this forces `f = r`. Hence
   `g` is the identity modulo `3`, and step 6 applies with `n = 3`, `m = 7`.
8. `eq_one_of_faithful`: the faithful case. By Cauchy's theorem and step 7, `7` does not
   divide the order of `Γ`. On `A = Q ⧸ 2Q` every `g` satisfies `g⁴ • a = a`: by step 4 if
   the rank is at most `3`, and by step 5 applied to the image `W` of `K` in `A` otherwise
   (`W ≠ 0` because `K ⊄ 2Q`, `W ≠ A` because `K ⊇ 2Q` and `K ≠ Q`). Write the order of an
   element `s` as `2^k m` with `m` odd; then `u = s^(2^(k+2))` satisfies `u^m = 1` and is
   the identity modulo `2`, so `u = 1` by step 6 and faithfulness. Thus `Γ` is a
   `2`-group. If it were nontrivial, of order `2^n`, it would have a subgroup of order
   `2^(n-1)` (`Sylow.exists_subgroup_card_pow_prime`), of index `2`, contradicting (NE).
9. `smallLatticeGroupTrivial`: the general case, applied to the image `Γ'` of `Γ` in the
   group of units of `Module.End ℤ Q`. The image acts faithfully, inherits (NE)
   (`Subgroup.index_comap_of_surjective`), and stabilizes `K`.
