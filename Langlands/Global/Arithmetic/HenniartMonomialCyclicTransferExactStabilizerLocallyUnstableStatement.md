# Cyclic transfer of spaced monomial associations with an auxiliary local twist condition

`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP}`
is a restriction of the spaced monomial transfer to data satisfying an
auxiliary local twist condition. It takes the arithmetic relative Weil family,
CM fields `F`, `E`, `D`, common Galois extension `L/F`, normal closure `Lg` of
`D/F` inside `L`, and the instances of
`HenniartMonomialCyclicTransferExactStabilizerStatement`. The extension `E/F`
has prime degree and is Galois. The Hecke character `ξ` of `D` is relatively
regular over `F` and conjugate-inverse. The cuspidal class `π` of matrix rank
`r + 1` is a weak automorphic induction of `ξ`. The local reciprocity family
and data `P`, `Ps` give the normalized spaced exact-stabilizer datum of Harris,
with even real degree and weights at distance at least two.
[Spaced monomial transfer](HenniartMonomialCyclicTransferExactStabilizerStatement.md)

## Auxiliary hypothesis

For each Hecke character `η` of `F` satisfying `η.HasNormKernel E`, one of
the following holds.

- The image of `E` in `L` lies in the image of `D` in `L`. For every `x : E`
  there is a `d : D` with `algebraMap D L d = algebraMap E L x`.
- For every `S : CuspidalOperatorRealization F r` with `S.isoClass = π`,
  `¬ S.HasTwistStableSupercuspidalComponent.{0, uP} η Ps.v`. In other words,
  at the auxiliary place `Ps.v`, every spectral presentation of `S` with a
  supercuspidal local component has that component in a different smooth
  isomorphism class from its twist by `η_{Ps.v} ∘ det`. The negated existential
  in the shared predicate quantifies over presentations of `S` at universe
  `uP`.
  [Local twist stability](../../Automorphic/Unramified/NonsplitTwistStablePair.md)

The hypothesis follows the spaced datum and precedes the instance for
`IsGalois E L`. The universes `uK` of the `p`-adic field, `uW` of the relative
Weil representations, and `uP` of the spectral presentations are independent.
The number fields occur in `Type`.

## Conclusion

There are families `πE` of positive-rank cuspidal classes of `E` and `A` of
complex representations of `W_{L/E}`, both indexed by `Fin k`. Each `A i` is
irreducible and unitary, and weakly associated with `(πE i).2`. The direct sum
of `A` is equivariantly isomorphic to the restriction of the induced
reciprocity representation of `ξ` along `W_{L/E} → W_{L/F}`. The multiset of
the `πE i` is unitary isobaric data and a weak base change of the singleton
data of `π`. Both the multiset and the direct sum include every occurrence.

## Provenance

Harris's proof of Proposition 4.8 attaches cuspidal classes to Mackey
constituents at prime cyclic steps in the normal closure tower. The present
transfer uses that induction for the containment case. In the other case the
auxiliary hypothesis gives the local alternative at `Ps.v` of
`RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement`, the restriction
of the existence clause of Arthur–Clozel III.4.2(a). For a class with a
supercuspidal component at `Ps.v`, a global determinant self-twist by a
norm-kernel character gives a local determinant self-twist there. The
hypothesis therefore also excludes the global self-twist for the class used
in this application of the lift. The two cases give the auxiliary condition
for cyclic transfer in the globalization of Henniart's construction.
[Restricted lift](../../Automorphic/Unramified/RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.md)

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p* (1998), Proposition 4.8 and its proof, printed pp. 201–203, and
  condition (4.12), printed p. 204. Registered `harris-1998-local-langlands`,
  SHA-256 `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Registered source](../../../notes/henniart/sources.md#ha98)
- G. Henniart, *Sur la conjecture de Langlands locale pour GLₙ* (2001),
  §§5.1 and 5.5, printed pp. 177–179, and §§5.8–5.12, printed pp. 180–182.
  Registered `henniart-2001-langlands-locale-gln-jtnb`,
  SHA-256 `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), Chapter III, Definition 4.1 and
  Theorem 4.2(a), printed p. 202, and the proof of (a), printed pp. 203–206.
  Registered `arthur-clozel-1989-base-change`,
  SHA-256 `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Cyclic transfer formulation](../../Automorphic/Unramified/IsobaricCyclicTransferStatement.md)
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe
  pour GLₙ en caractéristique non nulle* (2011), II.4.12, printed p. 96,
  on the local shape of lifts at a non-split place. Registered
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
