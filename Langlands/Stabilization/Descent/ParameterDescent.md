# Comparing the two endoscopic expansions

This module states the parameter identities of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2 and
VII.3.3, p. 790, in the coordinates of `ParameterCoefficients` and
`CentralizerDescent`. It isolates the reduction in VII.3.4–3.6 at places
satisfying the original restriction $S(\mathcal X)\subseteq V$.

## The two identities

Fix the system of triplets, coefficient data, a set $V$ containing the
ramified places in the application, and the outside coordinates `R`.
`Good` denotes the unit and reduction tests for this inclusion. A family
`D` of `Centralizers` supplies the quasi-split connected centralizers
and stable descent maps for all parameters on the inner occurrences.
Put $B_i(\mathcal X)=$ `descended R D i` evaluated at $\mathcal X$.
This is the auxiliary distribution of VII.3.2 with the component and
Tamagawa factors. `VII32Statement` is the assertion
$$
 SA_i(V,\mathcal X)=B_i(\mathcal X)
$$
for every quasi-split inner occurrence $i$ and every good parameter.
Here $SA_i$ is defined by the subtraction in VII.1.10 (2), p. 769.

`VII33Statement` equates the invariant distribution to `expansion` at
every good parameter outside `exceptional` of `ExceptionalParameters`.
In the fixed test and measure coordinates the right hand side is
$$
 \sum_j i(\tilde G,\mathbf G'_j)\,\mathrm{transfert}_j
 \left(\sum_{\mathcal Y\mapsto\mathcal X} B_{i_j}(\mathcal Y)\right)
 + B_{\rm pr}(\mathcal X).
$$
The family of `Term`s supplies the indices $j$, their transfer maps and
coefficients. `transferred` uses `Change.onStab` for the parameter map,
with the same finite-support sum convention as for `SA` and `AE`. The
principal contribution $B_{\rm pr}$ equals $B_i$ in the quasi-split inner
case and zero otherwise, following the principal datum convention after
VII.1.10 (3). This presentation uses linearity in the finite sums of the
formula. It requires the supplied parameter and orbital coordinates for
its interpretation and does not establish finiteness of parameter fibres.

## Reduction

`ParameterDescentStatement` assumes the root comparison of VII.1.7 (3),
p. 765, and `InnerExclusion`, the exclusion of the quasi-split inner case
from the particular triplets of III.6.2 used on p. 790. The main theorem
`VII33Statement` on the system is a premise. `DescentBelow n` is the
resulting implication for the inner comparison at dimensions of the
simply connected cover strictly less than $n$, quantified over all number
fields, finite sets of places, systems and choices at the indicated
universe. The first clause makes the induction step explicit.

The remaining clauses give VII.3.2 and stability of the recursive stable
coefficient at good parameters, then VII.1.10 (i) off the exceptional set
at good parameters. They also identify `expansion` with `AE` at **every**
good parameter. Thus if VII.1.10 (i) holds everywhere, the main formula
extends to good exceptional parameters as on p. 794. The reduction does
not prove the premise VII.3.3, independence of levels, or the extension to
arbitrary $V$ using VII.2.5.
