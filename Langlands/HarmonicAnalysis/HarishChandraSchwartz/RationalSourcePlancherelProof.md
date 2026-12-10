# Proof of the collected source Plancherel theorems

This module proves `RationalSourcePlancherelStatement` (module
`RationalSourcePlancherelAssembly`), with no hypotheses:

```
theorem rationalSourcePlancherel : RationalSourcePlancherelStatement
```

All names on this page are in the namespace `Langlands.HarishChandraSchwartz`,
and all modules are in `Langlands.HarmonicAnalysis.HarishChandraSchwartz`.

## What is proved

`RationalSourcePlancherelStatement` is the conjunction of eight propositions
at the field universe `u` and the representation universe `uV`. Following the
statement's Markdown, they come from Waldspurger (2003) as follows:

1. `RationalSourceSynthesisIsometryStatement`: the isometry of the synthesis,
   the first assertion of Théorème VII.2.5.
2. `RationalSourceSynthesisInverseStatement`: the Fourier family of the
   synthesis of an invariant family is that family (the inverse on the
   image), the second assertion of Théorème VII.2.5.
3. `RationalSourceSynthesisSurjectivityStatement`: the surjectivity of the
   synthesis onto the Schwartz space, Théorème VIII.1.1.
4. `RationalSourceCharacterInversionStatement`: the character inversion
   formula VIII.1 (3).
5. `RationalFixedCoefficientFinitenessStatement`: the finite dimensionality
   of the span of the `H`-bi-invariant coefficients of the discrete-series
   classes with a fixed central character, used in VIII.5 for Théorème
   VIII.1.2.
6. `RationalDiscreteSeriesOrbitFinitenessStatement`: the finiteness of the
   orbits of discrete-series classes with a nonzero `H`-fixed vector,
   Théorème VIII.1.2.
7. `GeneralLinearSourcePlancherelStatement`: the universal statement for
   `GL_n` with the diagonal torus at `K = GL_n(𝒪_F)`, namely that `K` meets
   the source's conditions on the compact and that the assertions of
   conjuncts 1–4 hold for every choice of the remaining source data at `K`.
8. `GeneralLinearSourcePlancherelRealizationStatement`: the realized
   statement for `GL_n`, namely source data for `GL_n` at the diagonal torus,
   a cocharacter with strictly decreasing coordinates and the compact
   `GL_n(𝒪_F)` on which `RationalSourceFourierData.PlancherelStatement`
   holds, together with the local form of Théorème VIII.1.2 for `GL_n`.

## Proof

The proof is the single term

```
rationalSourcePlancherelReduction rationalSourceComponentContinuity
  rationalSourceSynthesisInverse
```

that is, the Library reduction applied to the two published propositions
about wave packets:

- `rationalSourcePlancherelReduction` (module
  `RationalSourcePlancherelAssemblyProof`) proves
  `RationalSourcePlancherelReductionStatement`, the implication
  `RationalSourceComponentContinuityStatement →
  RationalSourceSynthesisInverseStatement → RationalSourcePlancherelStatement`.
  Its Markdown describes how it obtains each of the eight conjuncts from the
  two premises.
- `rationalSourceComponentContinuity` (module
  `RationalSourceComponentContinuityProof`) proves
  `RationalSourceComponentContinuityStatement`: Proposition VI.3.1, the
  continuity of the wave-packet map from the orbit-section spaces to the
  Schwartz space.
- `rationalSourceSynthesisInverse` (module
  `RationalSourceSynthesisInverseProof`) proves
  `RationalSourceSynthesisInverseStatement`: the second assertion of
  Théorème VII.2.5.

The universe parameters `u` and `uV` are passed through unchanged to the
three theorems. The theorem `rationalSourcePlancherel` depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`. Printed page = PDF page + 234.

- Proposition VI.3.1, printed p. 302.
- Théorème VII.2.5, printed p. 320.
- VIII.1, printed pp. 320–321: Théorème VIII.1.1, the assertions (1)–(3)
  and Théorème VIII.1.2.
- VIII.5, printed pp. 331–332, where the finite dimensionality of conjunct 5
  is used to prove Théorème VIII.1.2.
