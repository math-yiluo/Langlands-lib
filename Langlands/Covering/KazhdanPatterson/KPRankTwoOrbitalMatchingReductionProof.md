# Transferring the ordinary component formula to the cover

`kpRankTwoOrbitalMatchingReduction` proves
`KPRankTwoOrbitalMatchingReductionStatement`. Keep the exceptional set,
central labels and completion identifications supplied by the orbital
hypothesis. Apply `kpRankTwoFiniteTransfer` for the selected places and
measures. It gives positive pushforward ratios $r_v$ and a matching ordinary
tuple $g(k)$ for every anti-genuine tuple $k$. Write $g'(k)$ for that tuple
multiplied place by place by `kpMatchedTraceScale`.

The lemma `kpFiniteTestProduct_smul` moves the local scalars through the
test integrals and the ordered operator product. The product formula for
these scalars, with nonzero infinite power scale, gives

$$
 T(g'(k))=\operatorname{kpOrbitalWordScale}(V,n,r,1)\,T(g(k)).
$$

Use $T(g'(k))L(a,s)$ for the ordinary operators. Commutation with the
outside actions preserves the required fixed vectors. The hypothesis gives
trace class of the discrete compressions, and the displayed equality gives
the line remainder and transfers the positive-real-part condition.

For each contributing ordinary summand, take the local character lifts and
ordinary occurrences from the hypothesis. `kpOrdinaryComponentWeight`
expresses the weight using the product of ordinary characters times the
weight at a normalized tuple. Applying the same formula to the particular
normalized tuple from orbital matching identifies this last weight with the
specified label, phase and archimedean factor. The assumed relation between
the two ordinary characters passes from $g_v(k)$ to $g'_v(k)$ by linearity.
Local trace transfer on the chosen matches therefore replaces the character
of the occurring representation at $g'_v(k)$ by $w_v$ times the genuine
character at $k_v$. The total phase $u\prod_v w_v$ still has norm one.
Irreducibility and the required central action follow
from the lift conditions. This yields the entire labelled matching formula.
