# Geometric comparison on ordinary and admissible Hecke tests

`heckeGeometricCriteria` proves `HeckeGeometricCriteriaStatement` by
combining the recursion for the lower coefficients with the separation
argument for the geometric part of Lemma 7.2 in James Arthur, *A stable
trace formula I. General expansions*, §7.

## Cutoffs and stable nullity

This step proves the first conjunct of the statement, for an arbitrary
setting and an arbitrary place \(w\) of the given set (the private
theorems `cutoffs_of_stable` and `fibre_of_orbital`).

Send a local point \(x\) at \(w\), tagged by its component, to the sequence
of coefficients of \(\det((1+X)I-\operatorname{Ad}(x))\), viewed in
the completion at \(w\) (`localCoeffs`). This map is continuous on each
component by `Component.continuous_weylPolynomial_coeff` and
`AtPlace.continuous_equiv`. If one point is geometrically conjugate to
a central translate of another, the two sequences agree by
`MultipleGroup.GeometricallyConjugate.weylPolynomial_eq` and
`weylPolynomial_mul_central` (`localCoeffs_eq`).

The inverse image of a clopen set of sequences is therefore clopen on
each component and invariant under geometric conjugation of central
translates. These are the conditions of `GlobalCentralTorus.StableClopen`.
Restricting a test by the indicator of this set at \(w\) is precisely
the cutoff required by `GeometricTests.WeylCutoffs`, so `StableCutoffs`
gives `WeylCutoffs`.

For each form in the family of `StableOrbitalKernels`, its specified
support set lies in one fibre of this coefficient map. Choose the
sequence at any point of the set, or zero if the set is empty.
Disjointness from the fibre implies disjointness from the support set,
so the same family of forms exhibits `StableFibreKernels`.

## The coefficient system

`CoefficientSystem.Inputs` gives local finiteness of the nonzero
invariant parts, the elliptic support condition and boundedness of
preimages for transfer. Applying `coefficientInduction` gives a unique
solution for the lower coefficients and lower elliptic indices.
For every solution it also gives the support conditions
`CoefficientSystem.Supported` in both ranges and closure of the
resulting collection of coefficient cases under the chosen auxiliaries.

Apply `ellipticRationality` to that collection, using preservation of
global parts for each transfer. It gives `GlobalEllipticParts` and,
under the elliptic inputs, rational admissibility of every active
elliptic part. In the orbital range apply `orbitalGeneration` with
invariant generation, the restriction laws and the compatibility of
induction with transfer.

The elliptic covering assertion of `geometricExpansion` and the
orbital covering conclusion of `orbitalGeneration` give the required
domains. In both ranges `geometricExpansion`, together with the
matching of the proper transfers, then yields `ExpandsOn`
(`expandsOn_of_covers`). For every fixed test the invariant, endoscopic
and residual terms have finite support. The first two sums run over the
specified invariant indices and the residual sum over the extended
endoscopic indices in the quasi-split case. On matching tests the
endoscopic form is the weighted sum of the lower forms, with the
residual form added in the quasi-split case.

## Reading off coefficients

In both ranges `NormalizedTests` supplies the data for two steps.
`testMultipliers` gives local variation from separation and finite order.
The regular normalization and the stable subbasis give `StableSpan`.

In the orbital range (`orbital_criteria`), use these results and
`weylConstant` in `geometricExpansion` and reverse its two equivalences.
Equality of the endoscopic and invariant coefficients on the Levi
domain is equivalent to equality of the two forms on all tests. For a
quasi-split group, vanishing of the residual coefficients off the stable
subset is equivalent to vanishing of the residual form on stably null
tests.

For the elliptic range (`hecke_criteria`), the active parts meeting a
bounded set lie in the union of the corresponding finite sets for the
invariant input and for the lower fibres, the latter by
`properExpansion` (`locallyFinite_active`). Each active part is
rationally admissible by `ellipticRationality`. At a finite place in the
set of places, the Hecke space has stable cutoffs
(`GeometricTests.hecke_stableCutoffs`) and the normalized regular
kernel gives stable orbital detection
(`stableOrbitalKernels_of_regular`). By the first step these give the
required Weyl cutoffs and fibre kernels. Apply `admissibleReplacement`
using compact support modulo the central torus
(`GeometricTests.hecke_compactModTorus`) and `weylRegularity`. This
replaces each test by an admissible one with no larger support, preserving
stable nullity. The support of the difference misses every active locus.
`ellipticDetection` uses that replacement together with local variation
and the stable span to give `EllipticCriteria`. The same two equivalences
now compare coefficients on admissible elliptic indices with forms on
admissible tests.
