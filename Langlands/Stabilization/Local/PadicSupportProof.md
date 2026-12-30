# Proof of the exceptional support criterion

`PadicKey.padicSupport` proves [SupportStatement](PadicSupport.md). It
combines the first reduction by inversion in Mœglin–Waldspurger X.3.5
with geometric evaluation of the epsilon class in VIII.4.4. The conclusion
for an arbitrary exceptional set $X$ concerns the support of the defect as
a distribution in the ambient test.

## From regular values to geometric distributions

By `sourceGeom_support` the invariant parameter $R$ on the Levi takes only
finitely many values on the finite union of rational orbits supporting a
given geometric distribution. For that finite set of values,
`ClopenTests.supported_eq_sum` puts the distribution in the sum of the
local duals. Enlarging the index set to all parameters proves `orbitSupport`.
This step works without the characteristic zero assumption of the comparison.

Now fix a test class $f$ in `tests00`. Write $D_\delta$ for the endoscopic
weighted integral minus the ordinary one at $\delta$. If the two agree at
every point of the Levi strongly regular in the ambient group, the zero
almost compact class has the prescribed regular values of $\epsilon(f)$.
Uniqueness in `Realizes` therefore gives $\epsilon(f)=0$.

Choose an evaluation map $T$ using `EvaluationStatement`. By `orbitSupport`,
every $\delta$ in `sourceGeom` satisfies the support premise of the
evaluation identity in `Realizes`. Thus
$$
  D_\delta(f)=T(\delta)(\epsilon(f))=T(\delta)(0)=0.
$$
Conversely, `SourceStabilityLaws` puts each of the regular evaluations in
`regularGeom` and hence in `sourceGeom`. This proves the first equivalence
of `supportCriterion`.

## From test classes to support

On the ambient space, `away_eq` identifies `tests00` with `ClopenTests.away`
because the neighborhood filter of a singleton is the neighborhood filter
of its point. A raw test vanishing on $Q^{-1}(X)$ represents such a class by
`classOf_mem_away`. Agreement on every allowed class therefore forces each
$D_\delta$ to annihilate every such raw test. This is `ExceptionalSupport`
for arbitrary $X$.

For finite $X$, `supported_eq_annihilator` gives the converse by identifying
the support space with the annihilator of `away`. Composing the resulting
equivalence with [`PadicKey.reduction`](PadicKeyProof.md) under `Multiplies`
gives the row criterion. For every allowed test the transferred constant
term must vanish on each auxiliary row whose downstairs multiplier is
nonzero.

If all multipliers vanish, `reduction` gives agreement on every allowed
test, so the forward support argument applies for any $X$. When $X$ is
empty, `ClopenTests.supported_empty` makes every $D_\delta$ zero. The
coordinate criterion in `SourceStabilityLaws` restores the dual Haar line
on the Levi and the test measure line on the ambient group, giving
`EndoscopicWeightedIdentity`.

## Source and scope

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (2016), VIII.4.4, pp. 974–978, especially the proposition
and (1) on p. 975, and X.3.5, pp. 1164–1166, especially the reduction by
inversion on p. 1165. The support criterion is a consequence of these
formulas for the specified parameter maps. The proof assumes the epsilon
realization and the stated laws. It neither proves vanishing of the
multipliers nor removes the restriction on tests for nonempty $X$.

`moeglin-waldspurger-2016-twisted-stabilization-2`, PDF SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
