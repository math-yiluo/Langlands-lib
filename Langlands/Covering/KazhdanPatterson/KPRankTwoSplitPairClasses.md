# Ordered eigenvalues and rational split classes

Over a field $F$, `RegularSplitPair F` consists of ordered pairs of distinct elements of $F^\times$. The map `splitPairClass` sends such a pair to the rational conjugacy class of its diagonal matrix. The two orders give the same class by conjugation with the reversal permutation matrix. Conversely, equality of classes implies equality of traces and determinants. Thus $s_0$ satisfies $(s_0-t_0)(s_0-t_1)=0$, and the sum of the entries then determines $s_1$. This proves `splitPairClass_eq_iff`.

For a finite set $S$ of rational conjugacy classes, `splitPairsOver S` takes the full inverse image, retaining both orders. In `sum_splitPairsOver` the sum of a complex function $f$ on $S$ is written as the sum over classes outside the image of `splitPairClass` plus

$$
 \frac12\sum_{s\in\mathrm{splitPairsOver}(S)} f([\operatorname{diag}(s)]).
$$

The proof groups the sum by fibres. Each nonempty fibre has exactly two elements because reversal has no fixed point on distinct pairs. This count uses ordinary rational conjugacy, retaining central multiples.
