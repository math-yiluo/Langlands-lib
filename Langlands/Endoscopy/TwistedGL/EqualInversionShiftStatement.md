# Parameter shifts constant on inverted pairs

`EqualInversionShiftStatement` isolates a compact model calculation for the
tempered continuation in AGIKMS, Theorem 3.4.2, pp. 70–71. Lemma 3.4.1(3)
on pp. 69–70 gives the matching of weights for the upper permutation. The
reflected list and its permuted list are both ordered by decreasing weight.
An inversion therefore interchanges equal weights. Multiplication by a
common complex variable preserves those equalities.

For any permutation $\sigma$ of tempered irreducible admissible blocks, let
$s$ be a complex parameter with $s_i=s_j$ whenever $i<j$ and
$\sigma(i)>\sigma(j)$. The statement asserts existence and uniqueness of
both normalized values and the identity

$$
 N(\sigma,\pi,s) E_{\pi}(0,s)
   = E_{\sigma\pi}(\sigma 0,\sigma s) N(\sigma,\pi,0).
$$

Here $E$ is `extendParameterEquiv`, the linear identification keeping the
restriction to the maximal compact subgroup fixed. It need not intertwine
the group actions. The additive character and self-dual measure are fixed
on both sides.

This is a derived assertion. The holomorphy criterion of
`TemperedHolomorphyStatement` applies with real difference zero. In a
reduced decomposition each crossing involves one of the original
inversions. For a single crossing, the compact model of the normalized
operator depends on the difference of the two exponents. This explains
why only the inverted pairs occur in the hypothesis. The statement does
not address the continuation of a Whittaker functional.
