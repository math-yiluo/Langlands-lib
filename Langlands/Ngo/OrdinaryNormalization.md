# One normalization for the ordinary comparison

`Langlands.Ngo.OrdinaryNormalizationStatement` is a reduction of `OrdinaryPair.Comparison` for every ordinary pair $P$. Fix **any** Haar measure $dt$ on the rational points of the ambient regular centralizer. There is exactly one Haar measure $du$ on the endoscopic centralizer satisfying `P.Matching dt du`, the pushforward condition along a cameral torus isomorphism.

For this pair of measures the full comparison is equivalent to the following test, for every character $\chi$ satisfying `P.HasCharacter`.

$$
O^\chi_a(1_{\mathfrak g(\mathcal O)},dt)
 = (\# k)^{P.\mathrm{exponent}}\,SO_{a_H}(1_{\mathfrak h(\mathcal O)},du).
$$

The exponent is half the difference of the orders of the two full twisted discriminants on the geometric disc, ambient minus endoscopic. In Lean the subtraction and division are in $\mathbb N$. `OrdinaryResultantStatement` supplies nonvanishing, the even nonnegative difference, and the identification with every framed resultant order. The two ambient group measures are still normalized by their integral subgroups.

This is a derived normalization criterion for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.11 and Theorem 1.11.1, pp. 21–22, using the transport of Lemma 1.9.2 and the divisor relation in §1.10.3. The criterion leaves the displayed equality for the chosen normalization to be proved.
