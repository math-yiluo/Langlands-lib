# Choosing measures on a twisted Levi inserted in a tower

`intermediateSource` proves `IntermediateSourceStatement`. Write the two inclusions as $N\xrightarrow{Q}Y\xrightarrow{L}X$ and the measured direct inclusion as $P$. The aim is to use a single collection of measures on $Y$ in both restrictions.

## Comparing neutral centralizers

At a point regular in a Levi and in the ambient twisted group, `represents` shows that the centralizer model in the Levi also represents the ambient fixed subgroup after composing with the Levi inclusion. Indeed, `LeviCoordinates.fixed_le_levi` puts every ambient fixed section in the Levi. The intertwining square for the two adjoint actions and monicity of the inclusion give the equivalence of the two fixedness conditions there.

`neutralPoints_eq_of_isRepresentedBy` then identifies the neutral rational subgroup of the ambient model with the image of the Levi's neutral rational subgroup. Since the scheme inclusion induces a closed embedding on rational points, its restriction gives a continuous group isomorphism onto that subgroup. This is `neutralEquiv`.

## Choosing each neutral Haar measure

Fix a regular point $y$ of $Y$ and a model of its centralizer. `chooseAt` distinguishes three cases.

1. If $L(y)$ is regular in $X$, pull its neutral measure back through `neutralEquiv`. If also $y=Q(p)$ for a regular point $p$ of $N$, the direct comparison for $P$ is available because $P(p)=L(y)$. Compose its measure-preserving equivalence with the inverse of the equivalence for $L$. Injectivity of the Levi map for $L$ and equality of the composite group inclusions show that the resulting map is exactly the restriction of the group inclusion for $Q$.
2. Otherwise, if $y=Q(p)$ for a regular point of $N$, push its neutral measure forward along `neutralEquiv` for $Q$. Injectivity on twisted points makes $p$ unique.
3. In the remaining case take any Haar measure on the closed neutral subgroup.

## Assembling the intermediate source

The Haar measure on the rational points of the intermediate reductive group is right invariant by `rationalReductiveUnimodularity`. For the chosen neutral measures, `OrbitalMeasures.ofHaar` constructs the two orbital measures and normalizes their relative quotient by counting components. Restrict the character of $X$ along the group homomorphism for $L$. Its restriction through $Q$ is the character of $N$ by the composite identity and the data of $P$.

`Source.convergence` uses properness of semisimple orbits and weighted integrability to give convergence. The two common-point comparisons from `chooseAt` now allow the chart normalization argument of `SourceChartNormalizationProof` on both sides with the same intermediate source.
