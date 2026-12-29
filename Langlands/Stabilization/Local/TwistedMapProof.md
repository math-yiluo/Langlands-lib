# Evaluating the twisted local map by height components

`Twisted.twistedMap` proves the [geometric local map theorem](TwistedMap.md)
from the support comparisons, the abstract results on test quotients and
local maps, and the stated local and exterior hypotheses.

## The domain

`admissible_iff` uses `TwistedSupportStatement` on the ambient space,
with the exceptional test criterion supplied by `EpsilonGermStatement`
and the ambient ordinary Shalika laws. For a particular triplet,
`SeparatesTheta` identifies the semisimple fibre at the label of each
pinned point with its geometric conjugacy class among rational semisimple
points. Substitution in `sourceOver` retains the commuting unipotent
parts of the support. Indexing by the pinned points instead of their
image gives `Admissible`. Outside the list both conditions are vacuous.

## The regular locus and the almost compact class

The parameters for `Epsilon.GeometricData` come from the Levi coordinates.
At a common regular point the corresponding mass kills every test vanishing
near its label. Since that label belongs to the set $E$ used in the germ
expansions, `LocalData.span_le` places the regular span in the sum of the
local duals over $E$.

For `LocalData.detects`, suppose the orbital values vanish on common
regular points above a neighbourhood of a given parameter. Shrink the
neighbourhood to an open one and pull it back to the Levi regular locus
by the continuous parameter map. If an orbital value there were nonzero,
the open nonvanishing set would meet this preimage in a nonempty open
set. Density would give a common regular point contradicting vanishing.

The local finite dimensionality and germ data complete the inputs.
The ordinary Shalika and quotient laws provide the premises for the
germ, patching and evaluation results. Applying `EpsilonMapStatement`
with the exterior identity yields `Epsilon.Realizes`. This includes the
regular identity and uniqueness, a linear compact correction to the
exterior map, and a linear choice of almost compact representatives.

## Evaluation on every geometric distribution

The Levi support equality places any $\delta\in\operatorname{sourceGeom}(M)$
in the sum of the local duals over all parameters. Choose an extension
$R$ from `EvaluationStatement`. For $c_a$ the projection to the compact
component of height $a$, the same statement gives finite support of
$a\mapsto\delta\circ c_a$ **as a family of linear forms** and the identity

$$
 R\delta=\sum_a^{\mathrm{fin}}\delta\circ c_a.
$$

Thus the finite set of contributing heights can be chosen independently
of the test. Evaluating the equality at $\epsilon_{\tilde M}(f)$ and
using the geometric identity in `Epsilon.Realizes` for this $R$ gives

$$
 \left(\sum_a^{\mathrm{fin}}\delta\circ c_a\right)(\epsilon_{\tilde M}(f))
 = I^{\mathcal E}(\delta,f)-I(\delta,f)
$$

for every $f$ in the domain.
