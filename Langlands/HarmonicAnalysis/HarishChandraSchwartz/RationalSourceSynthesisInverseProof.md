# Théorème VII.2.5 at the source compact

This module proves `RationalSourceSynthesisInverseStatement`, the second
assertion of Waldspurger's Théorème VII.2.5 (J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, J. Inst. Math.
Jussieu 2 (2003), 235–333, printed p. 320) at the source compact and
measures:

```
theorem rationalSourceSynthesisInverse :
    RationalSourceSynthesisInverseStatement
```

For every Weyl section comparison `C`, under the hypotheses of
`SynthesisInverse.SynthesisInverseStatement`, the Fourier family of the
synthesis of a `C`-invariant finite-support smooth family is that family.

## Proof

The module `RationalSourceSynthesisInverseAssembly` proves the statement with
three propositions as hypotheses: Proposition VII.2.1 for the components of
invariant families, Corollaire VII.2.3, and the coverage of rational conjugacy
of semistandard Levi subgroups by the relative Weyl group. All three have
Library proofs:

- Proposition VII.2.1 (printed pp. 317–318) for invariant families, in the
  form `RationalSourceInvariantFourierWeylSumStatement`, is
  `rationalSourceInvariantFourierWeylSum` (module
  `RationalSourceInvariantFourierWeylSumProof`).
- Corollaire VII.2.3 at the source compact is `rationalSourceComponentVanishing`
  (module `RationalSourceComponentVanishingProof`).
- The Weyl conjugacy coverage is `GroupScheme.semistandardWeylConjugacyCoverage`
  (module `GroupScheme.Rational.SemistandardWeylConjugacyCoverageProof`).

The module proves the statement in two steps. First,

```
rationalSourceSynthesisInverse_of_invariantFourierWeylSum
    (h1 : RationalSourceInvariantFourierWeylSumStatement) :
    RationalSourceSynthesisInverseStatement
```

is the term `SourceSynthesisInverse.rationalSourceSynthesisInverse_of_inputs h1
rationalSourceComponentVanishing GroupScheme.semistandardWeylConjugacyCoverage`.
Then `rationalSourceSynthesisInverse` applies it to
`rationalSourceInvariantFourierWeylSum`. The universe parameters `u` (the
field) and `uV` (the representation carriers) are passed through unchanged.
