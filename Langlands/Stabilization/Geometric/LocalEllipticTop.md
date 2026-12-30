# Central top terms from the elliptic quotient of a unipotent fibre

Arthur, *A stable trace formula III*, §3, pp. 31 and 35–36, treats the
ambient terms of (3.3) and (3.5) at a central semisimple part by using
elliptic germ information on the coordinates left over after parabolic
vanishing. This module gives the two implications for the ordinary and
principal source terms of `LocalSourceMaps`.

## Inputs and induction

The implications take `EllipticUnipotentGermComparisonStatement` and
`EllipticUnipotentStableGermSupportStatement`, respectively, as explicit
hypotheses. This module does not prove these comparison statements.
The other inputs include a proper Levi, the two Levi covers with a finite
ambient family in an induction table, the respective descent data,
regular elliptic vanishing on cuspidal tests (also unstable in the stable
case), equisingular expansion, the spanning condition by central
deformations, and the germ expansion at the specified centres.
The ordinary comparison also takes coherence of the two source measures.

For the lower comparisons the hypotheses concern integrals and the
availability of developments at prior triplets. `prior_germs_of_comparison`
and `prior_stable_germs_of_stability` give the corresponding lower
germ assertions. In applying the elliptic statements, restrict selection
to earlier triplets using `priorPairs` or `priorStable`. The middle
terms already satisfy this restriction and retain their original maps.
The larger-Levi clause for the restricted **germs** follows because a
triplet cannot strictly precede itself. The larger-Levi clause for
**integrals** remains part of the local induction hypotheses.

## Passing to the translated basis

`parabolic_map` rewrites the induced fibre as the image of the span of
the parabolic vectors under the inclusion of the distribution space of
the centre. Injectivity gives `parabolic_span`.

* `ordinaryTop_of_elliptic` uses the common regular locus in the
  comparison statement. The preceding span result allows the choice
  of the actual parabolic subset of the translated basis. The two
  expansion hypotheses give support for both top maps. On that support
  `rowGermCoord_eq_regularCoord` identifies the coordinates in the
  distribution and support bases, giving `OrdinaryTop.central`.
* `principalTop_of_elliptic` uses the conclusion about regular stable
  rows. In the basis from `LocalStableAdaptation`, `stableLabels`
  is the union of the parabolic indices and the indices of stable
  vectors. Splitting a vector in the sum of the induced and stable
  subspaces, `stable_span` uses `parabolic_map` for the first part
  and `adapt_span` for the second. The support statement therefore
  forces zero coordinates outside `stableLabels`. The stable expansion
  puts every value in the fibre, so these are the required coordinates
  of `PrincipalTop.central` for the adapted basis. Its unstable
  parabolic test space equals the original one by `adapt_unsZeroTests`.

Neither application requires an identity of all top germs at the
current triplet.
