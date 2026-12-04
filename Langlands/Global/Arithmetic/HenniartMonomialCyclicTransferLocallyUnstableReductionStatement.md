# Reduction of the monomial cyclic transfer with an auxiliary local twist condition

`Langlands.Global.HenniartMonomialCyclicTransferLocallyUnstableReductionStatement.{uK, uW, uP}`
is the implication

```lean
Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{0, 0, uP, uP} →
HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}
```

The first premise is Harris's Proposition 4.8 for one-place problems satisfying the
exact-stabilizer condition, even real degree and spacing of weights. The second
premise restricts `CyclicPrimeIsobaricLiftStatement`, the Library's form of
Arthur–Clozel III.4.2(a), to the existence clause for a prime cyclic extension
of CM fields. It takes a cuspidal class with unitary central character that is
weakly induced from a unitary Hecke character and supercuspidal at two distinct
conjugate places. The norm-kernel character's global determinant twist moves
the cuspidal class, and the pair lies outside the non-split twist-stable case.
The theorem `restrictedCyclicPrimeIsobaricLiftSplitOrUnstable_of_cyclicPrimeIsobaricLift`
gives the implication from the unrestricted statement by applying
`restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift` with the
global and conjugate-place data.
[One-place Proposition 4.8](HarrisProposition48AuxiliaryExactStabilizerSpacedStatement.md)
[Unrestricted cyclic lift](../../Automorphic/Unramified/IsobaricCyclicTransferStatement.md)
[Restricted cyclic lift](../../Automorphic/Unramified/RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md)

This module states the implication and does not prove it; besides the
statement it proves only the restriction theorem above.

The conclusion concerns a prime cyclic extension `E/F`, a character `ξ` of `D`,
and its cuspidal weak automorphic induction `π` over `F`, with the spaced
exact-stabilizer datum at the auxiliary place `Ps.v`. The intended argument
distinguishes whether `E` lies in `D` inside the common Galois extension. If it
does, Proposition 4.8 supplies the automorphic classes of the Mackey children.
Otherwise let `η` have norm kernel `E`. The transfer hypothesis excludes a
supercuspidal component of a representative of `π` at `Ps.v` fixed up to
isomorphism by the local determinant twist by `η`. Proposition 4.8 supplies
supercuspidality at `Ps.v` and at its conjugate place, by spectral rigidity and
conjugate self-duality. Together these properties exclude a global self-twist
and a non-split twist-stable pair. The restricted lift then gives a unitary
cuspidal weak base change of `π` to `E`, to be associated with the single
Mackey constituent.
[Monomial transfer with the auxiliary twist condition](HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.md)

The returned families pair cuspidal classes over `E` with irreducible unitary
relative Weil representations. The isobaric sum of the classes is a unitary weak
base change, and the direct sum of the representations is equivalent to the
restriction of the induced reciprocity representation. The local field universe
`uK`, relative Weil representation universe `uW` and spectral presentation
universe `uP` vary independently.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p*, Invent. Math. 134 (1998), Proposition 4.8 and its proof, printed
  pp. 201–203, and condition (4.12), printed p. 204. Registered
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory
  of the Trace Formula* (1989), Chapter III, Definition 4.1 and Theorem 4.2(a),
  printed p. 202, and the proof of (a), printed pp. 203–206. Registered
  `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  The implication combines the restriction of the lift with the monomial
  Mackey decomposition.
