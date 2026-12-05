# A local direct test with a nonzero constant zeta value and its Fourier dual

Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), Theorem 3.3(2)–(3), printed p. 30, show that finitely many
tests `Φ_i` and coefficients `f_i` can be chosen so that the sum of the
quotients `Z(Φ_i, s + (n - 1)/2, f_i) / L(s, π)` is a nonzero constant.
The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81,
compares the global functional equations of two automorphic
representations written with `L`-functions and `ε`-factors. In a
comparison of the same kind written with global zeta integrals of
product tests, each place of a finite set needs a single local test
whose direct zeta integral has a nonzero continuation and whose Fourier
dual has a rational continuation. This module provides such a pair at
one finite place. It does not use Theorem 3.3(3). For a coefficient equal
to `1` near the identity it takes the indicator of a small compact open
neighborhood of `1`, built by `nonzeroCompactZetaTest`, whose direct
zeta integral is a nonzero constant, as explained in the proof below.

## Setting

`A` is a central simple algebra over the number field `F`, `p` is a
finite place of `F`, `K = F_p` is the completion, and `B = K ⊗_F A`
carries its module topology over `K` and the Borel σ-algebra
`placeBorel p`. `n` is the reduced degree of `A`. The additive measure
`finiteZetaAddHaar F A p` on `B` is induced from the scalar basis
`Module.finBasis F A`, and `finiteZetaCharacter F p` is the local
component of the standard additive character of `𝔸_F / F`. `q` and
`|·|` are the residue cardinality and normalized absolute value of `K`
(`CompletionPadic.topologicalData p`).

## Statement

`exists_finiteZeta_test_pair` assumes the two local propositions
`NonsplitAbsolutelyCuspidalZetaDataStatement` and
`IdempotentInductionZetaDataStatement`. It takes an admissible
irreducible complex representation `π` of `Bˣ` and a matrix coefficient
`f ∈ simpleCoefficients π` on `B` with `f(u) = 1` for all units `u` in
some neighborhood of `1`. It produces a set `C ⊆ B`, a Schwartz–Bruhat
function `φ` on `B` and rational functions `R`, `Rd` such that:

- `C` is compact, open and contains `1`;
- every `x ∈ C` is a unit with `f(x) = 1` and
  `|det(y ↦ x y)| = 1`, the determinant of left multiplication by `x`
  on the `K`-vector space `B`;
- `φ` is the indicator function of `C`, and `R ≠ 0`;
- `R` is the rational continuation in `q^{-s}` of the shifted zeta
  integral `s ↦ Z(φ, s + (n - 1)/2, f)` for `finiteZetaAddHaar F A p`
  (`HasShiftedSimpleZetaValue`);
- `Rd` is the rational continuation of the shifted zeta integral of the
  Fourier transform `simpleFourier (finiteZetaCharacter F p) n
  (finiteZetaAddHaar F A p) φ` against `x ↦ f(x⁻¹)`, where the inverse
  is `Ring.inverse`.

## Proof

`nonzeroCompactZetaTest` applied to `f` and the Haar measure
`finiteZetaAddHaar F A p` gives `C` and `φ` with the first three
properties. Since `f` and the modulus `|det|` are `1` on `C`, the
shifted direct zeta integral of `φ` and `f` is the constant Haar volume
of `C`, and `nonzeroCompactZetaTest` also records that this nonzero
constant rational function continues that integral. `divisionZetaPlaceContinuations`
gives rational continuations `R` of the same direct integral and `Rd` of
the dual integral. The direct integral agrees with `R` and with the
nonzero constant on right half-planes. By
`HasRationalContinuation.unique` the two rational functions are equal,
so `R ≠ 0`.
