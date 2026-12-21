# Multiplicity and the count of unit differences

Let $E$ be the cardinality of `matchedEqualPairs`, the pairs $i<j$ with
$L_i=L_j$ and $s_i=s_j$. Let $U$ count `matchedUnitPairs`, with the same
label condition and $s_i-s_j=1$. For every real $t$,
`matchedUnitPairs_add_slice_le` proves

$$
 U+\#\{i:t-1<\operatorname{Re}s_i\le t\}\le b+2E.
$$

## Proof

Consider the two arrays $f_i=(L_i,s_i)$ and $g_i=(L_i,s_i+1)$.
For each value $x$ in the union of their images, write $a,c$ for its
multiplicities in $f,g$. The sum of $ac$ counts all coincidences
$f_i=g_j$, so is at least $U$. The two sums of squares both count
all pairs with identical labels and exponents. The diagonal contributes
$b$ and the two strict triangular parts contribute $E$ each.

Take $k(x)$ to be the indicator of real part at most $t$. For these
integer multiplicities, $(a-c)^2\ge (2k-1)(a-c)$. The lemma `gradient`
uses this inequality with all terms moved to natural-number expressions.
Summing it, `pairs_cut` bounds the sum of $ac$ plus the difference of
the two counts below the cut by the sum of $a^2$. The difference counts
precisely the exponents in the stated interval.

## Speh criterion

If $U\ge b-1+2E$, every such interval contains at most one index.
In particular the labelled exponents are regular, and the consecutive
pair theorem forces the unit steps. For a packet evaluation with $b>1$,
`speh_of_matched_counts` uses the zero sum to centre this progression.

`speh_of_all_counts` allows the same hypothesis using `allUnitPairs`,
which counts $s_i-s_j=1$ with equal labels in either index order. Sorting
the arrays by decreasing real parts preserves $E$ and turns this count
into $U$. The resulting interval is transferred back along the inverse
permutation. The argument uses no symmetry of the packet under sorting.

These criteria are derived from finite multiplicity counting and the
packet interval theorem. The strengthened lower bounds are hypotheses.
