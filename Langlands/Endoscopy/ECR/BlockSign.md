# The sign at a two-factor splitting

This module derives the sign comparison used in `AubertData.ecr2` from the pair formula and the behavior of constituents under duality and twisting. The source is Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Lemma 4.1.2, Proposition 4.1.3 and the proof of Theorem 5.4.1. The derivation uses multisets of infinitesimal constituents in the catalog of §1.6.

Fix a representative $x$. Write $M$ and $N$ for `goodClasses` on the zero and nonzero coordinates, respectively. Each is stable under the involution $D$ by reversal of the individual weight strings. Let $R$ be the set of fixed classes with odd multiplicity in a multiset. The proof of `correction_eq` turns the sum with coefficients $x_i$ into the overlap weight of $N$ in $M+N$, since every nonzero coordinate equals one. Thus the value of the correction is $(-1)^c$ for $c=|R(M)\cap R(N)|$.

For a block function $W$ with multiset values, `blockSign` collects the constituents of all blocks with repetitions and evaluates $(-1)^r$, where $r$ is `pairCount`. Suppose $W$ gives the weight strings on good occurrences and intertwines duality on the supplied half of the other blocks. Write $T$ for the multiset contributed by this half. The full family contributes $T+D(T)+M+N$, the positive part contributes $T+D(T)+M$, and the negative part contributes $N$. By `pairCount_add` and `pairCount_union` their pair counts are

$$ |T|+r(M)+r(N)+c,\qquad |T|+r(M),\qquad r(N). $$

Consequently multiplying the full sign by the correction cancels $(-1)^c$ twice. This proves `correction_mul_blockSign` including the non-good summands, without a choice of labeling for either side.

`blockSign_factor` uses the equality of the factor's blocks with the twist of its side. If the twist acts on constituents by a bijection commuting with $D$, `pairCount_map` preserves the count. Applying this separately to the two chosen characters gives `ecr2_of_blockSign` for the specified output packets. It takes the pair formulas for the three parameter signs, compatibility of $W$ with the good blocks, duality and character twists, the inputs in `AubertData` and transfer of virtual sums as hypotheses. It does not prove these representation-theoretic inputs.
