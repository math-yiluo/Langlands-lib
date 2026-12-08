# Word derivatives on `U(r)` as combinations of compact word derivatives

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). This is the identity behind the bound of
`KPComplexJacquetUniformWordBound`, with the dependence on the parameter made explicit: it is
used to prove holomorphy in `s` (module `KPComplexJacquetChamberTerms`).

## The first-order identity on `U(r)`

For a matrix `X` and `g ∈ GL_r(ℂ)`, `upperConj X g` is the upper triangular part of `g X gᴴ`, and
`skewConj X g = gᴴ skew(g X gᴴ) g` is skew-Hermitian (`skewConj_mem`); `compactCoord X a g` are the
coordinates of `skewConj X g` in the basis `compactDirection ℂ r` of the skew-Hermitian matrices.
They are continuous in `g` (`continuous_upperConj_apply`, `continuous_compactCoord`).

`rightDerivative_eq_on_unitary`: for `h` in the principal series of `kpComplexCharacterFamily k s`
and `κ ∈ U(r)`,

`R(X) h(κ) = charDeriv k s (upperConj X κ) · h(κ) + ∑_a compactCoord X a κ · R(E_a) h(κ)`.

This is the identity in the proof of `exists_first_order_bound_uniform`.
`charDeriv_eq_add`: `charDeriv k s U = charDeriv k 0 U + ∑_i s_i · 2 Re(U_ii)`, so the
coefficient is affine in `s`.

## Expansions

An expansion term `(c, a, D)` (`ExpTerm`) consists of a function `c` of the parameter, a function
`a` on the group and a word `D`; it is admissible (`ExpTerm.Good`) if `c` is entire, `a`
continuous and `D` a word of skew-Hermitian matrices. `expEval l s h κ = ∑_{(c,a,D) ∈ l}
c(s) a(κ) R(D) h(κ)`. A function `T s h κ` has an expansion (`IsExp k T`) if some list of
admissible terms gives `T s h κ = expEval l s h κ` for all `s`, all `h` in the principal series of
`kpComplexCharacterFamily k s` and all `κ ∈ U(r)`.

Closure properties: `IsExp.zero`, `IsExp.word` (a skew-Hermitian word), `IsExp.add`, `IsExp.mul`
(multiplication by `c(s) a(κ)` with `c` entire and `a` continuous), `IsExp.sum` (finite sums),
`IsExp.precomp` (replacing `h` by `R(E) h` for skew-Hermitian `E`, which appends `E` to the words),
and `IsExp.congr`.

`isExp_iteratedRightDerivative`: for every word `Xs`, `(s, h, κ) ↦ R(Xs) h(κ)` has an expansion.
Proof by induction on the length, as for `exists_compactWordBound_uniform`. For `X :: Xs` apply
the first-order identity to `R(Xs) h`, expand `charDeriv k s` with `charDeriv_eq_add`, and rewrite
`R(E_a)(R(Xs) h)` with `iteratedRightDerivative_cons_eq` as `R(Xs)(R(E_a) h)` plus words of the
length of `Xs`.
