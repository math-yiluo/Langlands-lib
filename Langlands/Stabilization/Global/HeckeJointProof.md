# Joint spectral sums on a Hecke fibre

`Langlands.Stabilization.Global.heckeJoint` proves `HeckeJointStatement`.
It relates the spectral expansion at zero height to the Hecke components
in Arthur, *The Endoscopic Classification of Representations*, §3.3,
(3.3.1)–(3.3.4) and (3.3.10)–(3.3.15). The argument takes the two Hecke
expansions, the trace bounds, the eigenrelations and the identification
of the distribution at the given radius as hypotheses. The proof uses
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## From the total to a fibre

For each level test, `NormalizedDiscrete.labelTraceBound_of_components`
combines the absolute bounds for the main and proper compressions into a
`LabelTraceBound` on the label image. `Spectral.FixedRadiusStatement`
therefore gives the sum over all pairs of the specified radius. By the
hypothesis identifying the distribution with `NormalizedDiscrete.atRadius`,
its total is the value of the distribution on this test.

Fix a map $q$ on level families and a value $c$. The private lemma
`HeckeJoint.fibre_hasSum` applies `HeckeSpectrum.ExpandsAt.project` with
the image of the nonzero coefficients at this radius as its extra set.
This image is finite by hypothesis, even when its preimage is infinite.
The resulting convolution gives a test $g$ on which the distribution is
the coefficient at $c$ of the pushforward of the level expansion. By the
joint eigenrelation the coefficient of $g$ at each pair of the radius is
the original coefficient if $q$ sends its family to $c$, and zero
otherwise. This also holds where the original coefficient vanishes,
regardless of the multiplier there. Restrict the sum for $g$ along the
injection of the fibre into the set of all pairs of the given radius.
All terms outside its range vanish, giving `HasSum` on the fibre.

Taking the identity map gives the individual level components, by
`Finsupp.mapDomain_id`. For a map on classes, compose it with `classOf`.
The composition law `Finsupp.mapDomain_comp` and the regrouping law
`HeckeSpectrum.Expands.group` identify the result with
`HeckeStage.component`.

## Splitting the zero-height coefficient

By `Spectral.FixedRadiusStatement` the labelling map is injective, so on
any subset of pairs the map into the label image is injective. The
private lemma `HeckeJoint.summable_integrals` pulls back the summable
integrals of the absolute trace functions in `AbsoluteTraces` by this
injection. The integral triangle inequality
`norm_integral_le_integral_norm` gives absolute summability of the
integrated main traces and separately of each integrated proper trace.

At each pair `NormalizedDiscrete.coefficient_zero_split` expresses the
coefficient as the main integral plus the finite weighted sum of the
proper integrals. The private lemma `HeckeJoint.sum_split` multiplies the
individual proper series by the corresponding Levi coefficients, adds
this finite family of series and then adds the main series. The
pointwise splitting and uniqueness of the sum give the claimed identity
on each fibre.
