# Certified local cyclic base change of prime degree

`Langlands.BaseChange.certifiedLocalCyclicBaseChange` proves
`CertifiedLocalCyclicBaseChangeStatement.{uK, uV}` at arbitrary field and
representation universes. It gives one weak cyclic base-change map on
supercuspidal classes whose prescribed support is realized by a σ-lift of
every representative for every nonidentity σ. [Statement](CertifiedLocalCyclicBaseChangeStatement.md)

## The seven local inputs

- `sigmaLiftUniqueness` and `sigmaLiftTwist` supply local uniqueness and
  compatibility with twists, as in Henniart–Lemaire II.2.9, Remarks (2) and (4).
  [Uniqueness](SigmaLiftUniqueness.md), [twisting](SigmaLiftTwistProof.md)
- `discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion`
  obtains discrete-series lifts by globalizing the lower representation with
  `generalLinearDiscreteSeriesGlobalizationOfTwisted` and applying
  `cuspidalCyclicBaseChangeLiftAnyDegree`. The local argument uses
  `ellipticDiscreteTraceSeparation` and `genericSigmaEllipticDiscrete` to
  extract a σ-discrete lift. This is the globalization route of
  Arthur–Clozel I.6.3 and Henniart–Lemaire II.4.6–II.4.7. The generic elliptic
  criterion is Arthur–Clozel I, Lemma 2.11, and Henniart–Lemaire II.5.8.
  [Discrete-series existence](DiscreteSeriesSigmaLiftReduction.md),
  [globalization](../TraceFormula/GeneralLinearDiscreteSeriesGlobalizationOfTwisted.md),
  [global lift](../TraceFormula/CuspidalCyclicBaseChangeLiftAnyDegreeProof.md),
  [elliptic criterion](GenericSigmaEllipticDiscreteProof.md)
- `sigmaLiftFibre_of_ellipticTraceSeparation` uses the same separation theorem
  to identify the fibre with norm-trivial twists, as in Henniart–Lemaire II.4.8,
  Lemme (2). The separation proof passes from elliptic test traces to
  character values, removes a common determinant twist, and applies elliptic
  character orthogonality using Clozel (1991), Theorem 3.
  [Fibre](SigmaLiftFibreReduction.md), [elliptic trace separation](EllipticDiscreteTraceSeparationProof.md)
- `cuspidalSigmaLiftStructure_from_selfPair` uses discrete-series lift
  existence, `sigmaLiftUniqueness`, `sigmaDiscreteSeriesOrbitDecomposition`,
  and `sigmaLiftSelfPairLFactor`. The orbit decomposition follows
  Arthur–Clozel I, Lemma 2.8. The self-pair comparison, from Arthur–Clozel I,
  Proposition 6.9(i) and Henniart–Lemaire II.4.12, shows that the orbit blocks
  are supercuspidal and identifies the orbit length with the number of
  norm-trivial self-twists.
  [Forward structure](CuspidalSigmaLiftStructureFromSelfPair.md),
  [orbit decomposition](SigmaDiscreteSeriesOrbitDecompositionProof.md),
  [self-pair identity](SigmaLiftSelfPairLFactor.md)
- `cuspidalSigmaLiftExistence` gives the converse using
  `sigmaDiscreteDescent` and `sigmaLiftSelfPairLFactor`, following the descent
  of Henniart–Lemaire II.4.6(2) and the converse in II.4.12.
  [Descent](SigmaDiscreteDescent.md), [converse](CuspidalSigmaLiftExistenceProof.md)
- `cuspidalSigmaLiftConductor` supplies the conductor identity from
  Arthur–Clozel I, Proposition 6.9(ii), with the trivial rank-one partner.
  [Conductor identity](CuspidalSigmaLiftConductor.md)

## Certification for every generator

The prime-degree Galois group has a nonidentity element `σ₀`. Every
nonidentity `σ` generates the group by `mem_zpowers_of_prime_card`, so its
order is the extension degree. An element fixed by `σ` is fixed by the
whole group and hence belongs to the image of the base field by
`IsGalois.mem_range_algebraMap_iff_fixed`. This gives the `IsCyclicAlgebra`
instances for the comparison.

With the seven local inputs and `σ₀`,
`exists_weakCyclicBaseChange_sigmaLiftOnSupercuspidals` constructs `Ch`
from the multisets of supercuspidal blocks of the orbit products. It gives
(W1)–(W4) and, for each representative `A`, an admissible `σ₀`-lift `τ` with
supercuspidal support `Ch k π`. The support predicate supplies irreducibility
of `τ`, and `JacquetLanglands.padicSupercuspidalEssentialSquareIntegrability`
supplies essential square integrability of `A`.
[Weak cyclic base change from σ-lifts](LocalCyclicBaseChangeReductionProof.md),
[essential square integrability](../JacquetLanglands/PadicSquareIntegrabilityComparison.md)

In rank at least two, `sigmaLiftGeneratorIndependence` realizes both local
generators in a common cyclic extension of totally complex number fields with
split places. It uses one lower cuspidal globalization after a determinant
twist. The cuspidal lifts for the two generators have the same upper Euler
polynomials outside a finite set by arithmetic weak base change.
`cuspidalSpectralRigidityTC.2.2` identifies their upper cuspidal classes.
Transport at the distinguished place, uniqueness for `σ₀`, and cancellation
of the twists give the lift identity for `σ` on the original representations.
In rank one the comparison uses Hilbert 90 to identify the coboundary images
and hence the orbital integrals. These are the generator comparison of
Arthur–Clozel I, Theorem 6.2(c), and the passage to essentially discrete series
in Henniart–Lemaire II.4.6(3)–II.4.7.
[Generator independence](SigmaLiftGeneratorIndependenceProof.md)

The proof applies this comparison at carrier universe `max uK uV` for
the upper orbit product. With both generator orders identified with the
extension degree, it obtains an intertwiner and a trace constant for `σ`
on the same `τ`. The support of `τ` therefore certifies the same `Ch` at `σ`.
