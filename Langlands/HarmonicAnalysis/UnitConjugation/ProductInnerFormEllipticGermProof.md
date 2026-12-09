# The value at zero from regular orbital integrals on products of inner forms, proof

The module `Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermProof`
proves the proposition
`Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermIdentityStatement.{u}`
of `Langlands.HarmonicAnalysis.UnitConjugation.ProductInnerFormEllipticGermStatement` as the
theorem `Langlands.HarmonicAnalysis.UnitConjugation.productInnerFormEllipticGermIdentity`.
The statement is used unchanged, with no added hypothesis, at the single universe `u` of all
its types. The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Statement

Let `ι` be a finite index type. For each `i`, let `K i` be a nonarchimedean local field of
characteristic zero, `A i ≃ₐ M_{n i}(K i)` and `B i ≃ₐ M_{m i}(D i)` central simple
`K i`-algebras of reduced degree `n i` (with `D i` a division algebra), and `T i` a field
extension of `K i` of degree `n i` embedded in both by `iA i` and `iB i`. The unit groups of
`∀ i, A i` and `∀ i, B i` carry measures `μA`, `μB` that are the products of the measures
`reducedTraceUnitHaar (K i) (A i) (ψ i)` and `reducedTraceUnitHaar (K i) (B i) (ψ i)` for unitary
additive characters `ψ i`, and `μT` is a Haar measure on `(∀ i, T i)ˣ`. Let `fA` and `fB` be
Schwartz–Bruhat functions on `∀ i, A i` and `∀ i, B i`. Suppose that for every `a` in a
neighborhood of `0` in `∀ i, T i` whose coordinates `a i` generate the fields `T i`, the orbital
integrals of `fA` at `jA a` and of `fB` at `jB a` agree for all centralizer measures
determined by `μT` and all compatible quotient measures. Then
`fA 0 = (∏ i, (-1) ^ (n i - m i)) * fB 0`. The page of
`ProductInnerFormEllipticGermStatement` gives the hypotheses in full.

## Sources

The one-factor comparison is Rogawski, *Representations of GL(n) and division algebras over a
p-adic field*, Duke Math. J. 50 (1983), Theorem 2.2 (printed p. 171) and §3, Lemma 3.3 (printed
pp. 175–177), on the Lie algebra; see also Clozel, *The fundamental lemma for stable base
change*, Duke Math. J. 61 (1990), §7, (7.4)–(7.5) (printed p. 299), and Arthur–Clozel, *Simple
algebras, base change, and the advanced theory of the trace formula* (1989), Chapter I,
Lemma 3.7 (printed p. 27). The Euler–Poincaré function on the Lie algebra follows the group
version of Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988), §2, as described on the page
of `Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionProof`. The product form is
derived from the one-factor comparison for the centralizers of semisimple elements, which are
products.

## Proof

The theorem is the term

`productInnerFormEllipticGermIdentity_of_single
  (innerFormEllipticGermIdentityReduction EulerPoincare.lieAlgebraEulerPoincareFunction)`.

All three theorems are stated at the universe `u` of the target:

- `Langlands.HarmonicAnalysis.EulerPoincare.lieAlgebraEulerPoincareFunction` (module
  `Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionProof`) proves
  `LieAlgebraEulerPoincareFunctionStatement.{u}`. For every nontrivial unitary character `ψ` and
  every `n > 0` there is a nonzero constant `K`. On every central simple algebra `B ≅ M_m(D)` of
  reduced degree `n`, the Euler–Poincaré function for `reducedTraceUnitHaar` has value
  `(-1)^{m-1} K` at `0`. At every integral regular elliptic element its orbital integral is the
  inverse volume of `Tˣ / Fˣ`.
- `innerFormEllipticGermIdentityReduction` (module `InnerFormEllipticGermIdentityReduction`)
  proves `InnerFormEllipticGermIdentityReductionStatement.{u}`, the implication from
  `LieAlgebraEulerPoincareFunctionStatement.{u}` to `InnerFormEllipticGermIdentityStatement.{u}`.
  Applied to the previous theorem it gives the one-factor comparison
  `f_A(0) = (-1)^{n-m} f_B(0)` for tests on `M_n(F)` and `M_m(D)` whose orbital integrals agree
  far along matching elliptic rays.
- `productInnerFormEllipticGermIdentity_of_single` (module
  `ProductInnerFormEllipticGermReduction`) proves `ProductInnerFormEllipticGermReductionStatement.{u}`,
  the implication from `InnerFormEllipticGermIdentityStatement.{u}` to
  `ProductInnerFormEllipticGermIdentityStatement.{u}`. It moves to contracting even-power rays in
  the common product torus. It uses the product quotient measures for the closed orbits, and
  expands both product tests as finite sums of pure tensors. The one-factor comparison then
  replaces each coordinate orbital functional, by induction over the coordinates, with its
  signed value at zero.

The Markdown pages of these three modules describe their proofs.
