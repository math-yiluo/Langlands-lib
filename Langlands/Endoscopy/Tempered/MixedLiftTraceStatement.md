# The action at a pure block lift

`MixedLiftTraceStatement` relates the inducing extension to the action
on a generic constituent for a tempered `ProperInduction`. It is a derived
form of the comparison in AGIKMS, Theorem 1.8.1(1), §1.10 and Lemma 6.3.1,
with the source restriction in Appendix D.2. The general linear slots may
be permuted and twisted together. The statement imposes no separate
self-duality condition on each slot.

## Transfer at the original lift

Write $y$ for the residual key and $s$ for its component. The original lift
acts on the Levi by $(g,h)\mapsto(\theta(g),h)$. Assume a positive period
for $\theta$ and an extension $U$ fixing the one-dimensional GL Whittaker
space. The input `CycleComparison T 1` uses the actual family $T$ at this
lift. It specifies the cycle character identities, the single transfers,
the stable product and the full defining point trace on matching tests
for the ordered cuts. The multiplier $1$ leaves the inducing extension
unchanged. The comparison does not prescribe the extension separately on
each inducing class.

The packet assumptions are the endpoint convention, the two presentation
hypotheses, ordered image and lifting, cut geometry, `ResidualData`,
uniqueness of Whittaker forms away from even orthogonal groups, and
pairing, multiplicity freeness and ECR2 for tempered keys of the residual
group strictly smaller than the ambient group. The GL character and
transfer inputs are explicit. No degree decrease for these inputs is
inferred merely from the existence of an extension.

For every residual packet occurrence $j$ the conclusion at the original
lift is

$$
 E_j=\langle s,j\rangle\,(U\otimes 1).
$$

Put $a=(1,\varepsilon)$ with $\varepsilon$ the `OrderedSwap.shift` for
$s$. It is the chosen involution in the outer case with negative sign
and the identity otherwise. Every inducing Whittaker form is fixed under
$\pi_j(a)E_j$. This distinction matters when the pairing is negative.

## Restriction and the original induced operator

Let $n$ and $m$ be the point indices of the residual and ambient identity
subgroups, respectively. The sum of residual Whittaker dimensions is $n$.
With $k=2$ for the split $O(0)$ residual key and $k=1$ otherwise, $kn=m$.
For the induced conclusions assume the stated topological, measure,
smoothness, cell geometry, admissibility and splitting conditions, with
Whittaker multiplicity at most one on each connected summand. The
`ShiftChart` hypotheses concern the original normalized operators and
their regular charts at the translated representatives. They apply only
when the inducing Whittaker space is nontrivial.

The induced dimension at $j$ is $k$ times the residual dimension, and
the **original** induced self-map fixes every Whittaker form under
precomposition. `WhittakerRestriction.ConnectedTrace` gives identity on
every generic occurrence, the equality of full and restricted operator
sums on tests extended by zero, and the expansion on the identity subgroup
with division by $m$. The total normalized generic coefficient and the
normalized value on the separating test are both one. The sums keep
repeated occurrences. These conclusions use the original self-map even
when the comparison of Whittaker forms uses the translated lift.
