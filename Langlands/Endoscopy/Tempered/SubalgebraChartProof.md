# Detecting subalgebra membership by the exponential

`subalgebraChart` proves `SubalgebraChartStatement`. Its auxiliary theorem
`eventually_exp_mem_iff` uses `smallExponentialSubalgebra` on one common
closed ball $B$ of positive radius centered at zero. The function
$x\mapsto\exp(x)-1$ maps $B$ bijectively to itself and restricts to a
bijection of $B\cap S$ with itself. If $x\in B$ and $\exp(x)\in S$,
then $\exp(x)-1\in B\cap S$. Its preimage in $B\cap S$ equals $x$ by
injectivity on $B$. The converse follows by adding the identity to the
image in $S$.

By continuity of $i$ at zero and of the chart $e$ at zero, on a sufficiently
small open neighborhood in the chart source we therefore have
$$
e(x)\in P\iff \rho(e(x))\in S\iff i(x)\in S\iff x\in W.
$$
After restricting to that neighborhood, the chart and its inverse take
the indicated subspaces into one another. `restrict_chart` lifts both
functions to the subtypes. Their inverse identities and continuity on
their respective domains follow by composing with the subtype embeddings.
This gives the desired chart and the inclusion identity.
