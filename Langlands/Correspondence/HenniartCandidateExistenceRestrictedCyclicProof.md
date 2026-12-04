# Henniart candidate existence from restricted cyclic transfer and geometry

The theorem `Langlands.Henniart.candidateExistenceRestrictedCyclic` (module
`Langlands.Correspondence.HenniartCandidateExistenceRestrictedCyclicProof`)
proves

```lean
CandidateExistenceRestrictedCyclicStatement.{uK, uW, uV, uP, uE, uQ}
```

with all six universe levels independent. It assumes the six premises of
the statement: the cuspidal geometric theorem with multiplicity and the five
restricted cyclic transfer inputs. The proof has three steps. The axioms
reported for the theorem are `propext`, `Classical.choice` and
`Quot.sound`.
[Statement and registered sources](HenniartCandidateExistenceRestrictedCyclicStatement.md)

## 1. The spaced form of Harris's Proposition 4.8

`Langlands.Global.Harris.proposition48RestrictedCyclicReduction`, used at
levels `uF := uK` and `uV := uP`, proves that twenty inputs together imply
`Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}`. The proof
passes the premises of the target as six of these inputs. They have the
same universe levels as in the target:
`Harris1998Theorem12CuspidalMultiplicityStatement.{0, uP, uP}`, and the
restricted regular induction, stable descent, supercuspidal descent, tower
comparison and complex-place comparison statements, each at
`{0, 0, uP, uP}`. The other fourteen inputs are the following Library
theorems.

- `proposition48ExactStabilizerAuxiliaryRankOne` gives the rank-one
  construction. `proposition48AuxiliaryParityNormalization`,
  `proposition48AuxiliaryParityUntwist` and
  `proposition48ExactStabilizerParameterUntwist` give the parity and
  parameter comparisons.
- `proposition48MackeyStep` gives the Mackey step.
  `proposition48ExactStabilizerMackeyInheritance` and
  `proposition48ExactStabilizerParityInheritance` give its inheritance laws.
- `proposition48RestrictedCyclicDistinctness`,
  `proposition48RestrictedCyclicPrimeBranch` and
  `proposition48RestrictedCyclicSingletonBranch` give the restricted
  distinctness statement and the prime and singleton branch reductions.
- `cuspidalSpectralRigidity` identifies families of cuspidal classes
  whose finite sums have the same Euler polynomials.
  `proposition48IsobaricInvariance` upgrades equality of Euler systems
  to Galois invariance of the isobaric multiset.
  `cyclicWeakInductionSupercuspidal` concerns a prime-degree cyclic
  extension and a base place with a unique place above it, which is a
  hypothesis of the statement. Suppose the inducing class has a
  supercuspidal component at that place, inequivalent to the components
  of its nonidentity Galois conjugates there. Then every cuspidal weak
  induction of it has a supercuspidal component at the base place.
  `cuspidalComplexParameterBridgeTC` proves three statements over
  totally complex fields. It gives the existence of complex-place
  parameters of a cuspidal realization, and shows that a full family of
  these parameters determines its infinitesimal character. It then
  compares regular algebraicity. A character matching the parameters is
  regular algebraic exactly when every parameter list is Clozel regular
  algebraic.

This step is the proof of Harris (1998), Proposition 4.8 (pp. 201–203),
in the multiplicity-bearing form of Henniart (2001), §5.5.
[The restricted Harris reduction](../Global/Arithmetic/HarrisProposition48RestrictedCyclicReductionProof.md)

## 2. The single-field construction

`candidateExistenceExactStabilizerSpacedTCReduction`, used at levels
`{uK, uW, uP, uE, uQ}`, gives
`CandidateExistenceStatement.{uK, uW, 0, uE, uQ}` from four hypotheses.
The proof supplies them as follows.

| Hypothesis | Supplied by | Source |
| --- | --- | --- |
| `Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP}` | step 1 | Harris (1998), Proposition 4.8 |
| `AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP}` | `associatedSupercuspidalInductionTC` | Henniart (2000), Théorème 2.4 |
| `RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP}` | `relativeCertifiedPoleComparisonsTC` | Henniart (2000), Corollaire 2.4 and Lemme 2.8 |
| `HenniartCompositeMapTCStatement.{0, uK, uW, uP, uE}` | `henniartCompositeMapTC` | Henniart (2000), §3.8 |

The three analytic theorems are the totally complex forms of
`associatedSupercuspidalInduction`, `relativeCertifiedPoleComparisons` and
`henniartCompositeMapProperties`. Each applies its general form, whose
proof does not need the base field to be totally complex. The
construction uses its inputs as follows.

- The spaced proposition and the supercuspidal induction globalize the
  finite-factoring Weil classes. The construction chooses one CM base,
  of even real degree, that serves every intermediate field of a finite
  Galois extension of the local field. Let `v` be the prescribed place of
  this base. Brauer's induction theorem reduces the span to inductions
  `Ind_{W_A}^{W_{F_v}} η` of modulus-one characters `η` of the Weil
  groups of finite extensions `A` of `F_v`. For each Brauer generator,
  `Langlands.Global.exists_regularHeckeInduction_datum_at` works in two
  steps.
  1. The character-realization theorem
     `harrisDatumCharacterRealizationExactStabilizerSpaced` constructs a
     conjugate-inverse, relatively regular Hecke character `ξ` of the
     inducing field `D`, together with its spaced exact-stabilizer
     Proposition 4.8 datum (Henniart (2000), §§3.5–3.6, Lemmes 1–3).
  2. The spaced proposition takes `ξ` and this datum as hypotheses and
     gives a cuspidal weak automorphic induction `π` of `ξ` to the base
     (Harris (1998), Proposition 4.8, as quoted in Henniart (2000), §3.4).

  Let `u` be the place of `D` above `v`, which is unique. The theorem also
  gives a complex number `z` of modulus one. Twisting the local Weil
  induction from `u` to `v` of the character of `ξ_u` by the unramified
  character of `z` gives exactly `Ind_{W_A}^{W_{F_v}} η`. Théorème 2.4
  identifies the local component of `π` at `v` with a normalized
  induction of unitarizable supercuspidals. By
  `Langlands.Henniart.Numerical.exists_weilImage_realizeExact_monomialTC`,
  this twisted induction is therefore the exact realization of an element
  of the relative Weil image at `v`. After restriction to the local
  field, every finite-factoring class lies in this image.
- The certified pole comparisons give, through the pole pairing of
  Henniart (2000), §2.8, a generated positive isometry between the
  relative Weil and automorphic images.
- The composite-map theorem gives the `HenniartProperties` of the
  candidate. The candidate is the transport of this isometry to the
  local field along the completion isomorphism.

[The single-field candidate construction](HenniartCandidateExistenceExactStabilizerSpacedTCReductionProof.md),
[Théorème 2.4 over totally complex base fields](../Automorphic/AssociatedSupercuspidalInductionTCProof.md),
[certified pole comparisons](../Global/Factors/RelativeCertifiedPoleComparisonsTCProof.md),
[composite map](../Global/Factors/HenniartCompositeMapTCProof.md)

## 3. The supercuspidal carrier universe

For a prime `p`, a p-adic field `K`, a finite group `Q` and a
homomorphism `q` from the absolute Galois group of `K` to `Q`, step 2
gives a Weil submodule `W`, a supercuspidal submodule at carrier universe
`0` and a candidate `Φ` at `q`. `LatticeMap.carrierPostcompose` composes
`Φ` with the isomorphism of supercuspidal lattices from carrier universe
`0` to `uV`. Its domain is still `W`, so the first component of
`IsCandidate`, which states that `W` contains the full finite-factoring
submodule for `q`, carries over unchanged.
`LatticeMap.henniartProperties_carrierPostcompose` transports all of
`HenniartProperties`: the isometry, the degree and basis comparisons, the
dual and twist compatibilities, the rank-one and determinant
normalizations, and the pair \(L\)- and \(\varepsilon\)-factor laws in
the same local-constant universe `uE`.
[Carrier transport](HenniartCandidateCarrierTransport.md)

Taken together, the steps implement the candidate construction of
Henniart (2000), Théorème 3.1 and §§3.3–3.8 (pp. 448–451). The paired
statement records the sources with their locators, the normalization of
the candidate and the restrictions on the cyclic premises.
