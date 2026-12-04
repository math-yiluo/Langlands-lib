# Unit eigenvectors for the cyclic induction transfer factor

`CyclicInductionEigenunitStatement` concerns `p`-adic fields `F` and
`E` in independent universes. `E` is a finite extension of `F`,
compatible with the `ℚ_p`-structures, and the two fields have equal
absolute ramification indices, so `E/F` is unramified. Let `σ` be an
`F`-automorphism of `E` with `IsCyclicAlgebra σ d`, so `[E:F] = d`
and `σ` has order `d`. Then for every natural number `m` there is
`e ∈ E` with normalized absolute value `1` and

`σ e = (-1)^{m(d-1)} e`.

The theorem `cyclicInductionEigenunit` proves it.

## Proof

Let `s = (-1)^{m(d-1)}`, an element of `F`. Its norm from `E` to `F` is
`s^d = (-1)^{m d (d-1)} = 1`, because `d(d-1)` is even. The cyclic form
of Hilbert's Theorem 90 in the Library,
`IsCyclicAlgebra.exists_unit_div_sigma_eq_of_norm_eq_one`, gives a unit
`y` of `E` with `y / σ y = s`. Since `s² = 1`, this gives `σ y = s y`.

The uniformizer `ϖ` of `F` has order `1` in `E`, by
`ramificationIndex_mul_ord_relative_algebraMap` and the equality of
ramification indices. Put `e = ϖ^{-n} y`, where `n` is the order of `y`
in `E`. Then `e` has order `0`, so its normalized absolute value is `1`.
Since `σ` fixes `ϖ`, also `σ e = s e`.

## Source

Henniart–Herb, *Automorphic induction for GL(n) (over local
nonarchimedean fields)*, Duke Math. J. 78 (1995), Lemma 3.2,
pp. 139–140, requires an element `e₀` with
`σ e₀ = (-1)^{m(d-1)} e₀` in the definition of the transfer factor. They
take `e₀ = 1` when `m(d-1)` is even and observe that `e₀` can be chosen
to be a unit when `E/F` is unramified. Their proof chooses `e₀` in the
quadratic subextension. The proof here uses Hilbert 90 in `E` instead.
The transfer factor itself is that of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires : un lemme fondamental*,
Canad. J. Math. 43 (1991), II.4, pp. 857–858.
