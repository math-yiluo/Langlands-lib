# The exceptional simple transfer on the globalized Hecke class

`LateSiegelDefectStatement` gives a conditional specialization of Arthur,
*The Endoscopic Classification of Representations*, Lemma 7.3.2, p. 406,
in the case with two simple contributions. It uses the common restriction
from Lemma 5.1.4, pp. 258–259, and the product on the composite datum
as in Lemmas 5.4.5–5.4.6. It concerns the simple term of the ordinary
comparison. The proper Levi terms in the discrete expansion of the
ordinary group are treated separately in [LateProperLevi](LateProperLevi.md).

## The restricted test

Fix an [assembly](LateAssembly.md), a Hecke parameter and a cuspidal
embedding. Take $\psi$ to be the image of the assembled blocks with
their actual degree. For a [transferred class](LateProductTests.md) $H$
let $S_H$ be the Hecke component at $c(\psi)$ using its specified stage,
map and class expansion. Assume the rank bound, separation and injectivity
of the class map. Write $t_0$ for the desired standard value.

`Late.Siegel.Origin` requires twisted stabilization. For every resulting
system of expansions one supplies the [Siegel pair](LateSiegelComparison.md)
$k,k'$ for $\psi$, its compatible span and a linear standard form $T$ on
the symmetric tests at $k$. The stage, transfer, expansion at $t(\psi)$
and included test $f_0$ at $k$ must jointly equal $H$, with $T(f_0)=t_0$.
The prediction in the span condition is

$$
  \frac{m}{|\mathcal S|}\,\epsilon(s_\psi)T,
$$

where $m$ is `Late.orbitCount`, $\mathcal S$ is `Late.components` and the
Arthur element is formed from the same blocks. Write $S_k,S_{k'}$ for
the two simple contributions, $o_k,o_{k'}$ for their outer orders and
$L_k,L_{k'}$ for restriction to the common image $M$. `Pair.other` evaluates
$S_{k'}/o_{k'}$ on a chosen preimage of each $z\in M$.

## The supplementary inputs

* There is a [supplementary block](LateSupplement.md) $i$ at the given
  places. At each place detecting its doubled coordinate assume the
  [spectral relation](LatePrincipal.md) on compatible families, the
  [leading tests and tensor series](LateSupplementRows.md). The two
  factors in the series are a common function $A$ and `Pair.other`.
  In particular the second factor is specified by Hecke values before
  identifying it with a linear form on $M$.
* If the block has smaller degree, require some nonzero value of $A$.
* In the single-block case, given distinct local occurrences at every
  auxiliary place, require $o_k=m$ and a map $p$ of tests identifying
  $A(p(f))$ with $S_k(f)/o_k$. Require [duality tests](LateDualTest.md)
  for $T$ and $L_k$ at one of these places.

The conclusion supplies `Late.Supplement.Defect` in the precise form
used by [LateStableValues](LateStableValues.md), and gives
$S_H(H.\mathrm{test})=(m/|\mathcal S|)\epsilon(s_\psi)t_0$.
The construction assumes the indicated analytic comparisons and local
realizations. In particular it does not prove stabilization, the transfer
span, or the enlarged-degree trace identity from the assembly.
