# The two geometric comparisons on the domains of §7

`HeckeGeometricCriteriaStatement` assembles a conditional form of
the geometric assertions of Arthur, *A stable trace formula I. General
expansions*, §7, pp. 91–97, in particular Lemma 7.2. It uses the
admissibility convention of §1, the ordinary elliptic indices of §2,
and the transfer and inverse rows of §5. The comparison is an
equivalence. Neither equality of the coefficients nor stability of the
quasi-split residual is assumed.

## Inputs to the recursion

Fix a collection of settings over one number field with specified
auxiliaries, closed under passage to them. The invariant coefficients
are supplied. `CoefficientSystem.Inputs` imposes local finiteness of
their nonzero parts, the support restriction on the invariant elliptic
coefficients and boundedness of preimages for transfer. The proper
transfers must admit matching tests, including admissible matches,
and give the indicated pullbacks of stable basis vectors. Also assume
`PreservesGlobalParts`, the compatibility of defined images with global
classes, allowing representatives on the quasi-split inner form.

There is a unique solution for the lower coefficients and lower
elliptic indices in these fixed choices. They come from the stable
restriction of each smaller family. The induction order allows smaller
derived dimension and, at equal dimension, passage from a non-quasi-split
group to the quasi-split case. No smaller-group coefficient comparison
is required for the equivalences.

## Expansions and comparison

In each range `ExpandsOn` gives support in the specified domains,
finiteness of the three expansions on every fixed test, their values
as sums, and the endoscopic expression as the weighted sum on matching
tests plus the residual in the quasi-split case. The residual uses the
whole extended endoscopic basis before the stability assertion.

For the criteria, `NormalizedTests` requires normalized regular
orbital sums detecting stable nullity, a stable subbasis, and separating
test multipliers of finite order on the invariant distributions in the
sense of `StableMultipliers.FiniteOrder`.

* In the elliptic range the domains are
  \(\Gamma^{\mathcal E}_{\rm ell},\Delta^{\mathcal E}_{\rm ell}\).
  All their indices lie over global parts. For the Hecke space of
  `GeometricTests.hecke`, with at least one finite place in the set
  of places, admissible replacement holds on the active parts.
  Equality on admissible invariant indices is equivalent to equality
  of forms on admissible tests. In the quasi-split case vanishing off
  the stable subset on admissible endoscopic indices is equivalent to
  stability there.
* For the ordinary orbital range assume generation of the invariant
  blocks from elliptic Levi inputs, the Levi restriction laws and
  compatibility of induction with transfer at every auxiliary step.
  These are the hypotheses of `OrbitalGenerationStatement`. The domains
  are the extended sets \(\Gamma^{\mathcal E},\Delta^{\mathcal E}\)
  obtained from the Levi families. The analogous two equivalences
  hold on all tests, with no finite-place requirement.

The statement also gives the local implications used in the elliptic
argument. Stable clopen cutoffs give cutoffs by Weyl coefficients, and
stable nullity detected on single stable orbits modulo the central
torus can be detected on single Weyl fibres. The finite-place hypothesis
enters when applying the cutoff argument to the Hecke space.
