# Counting the two orientations of a weight pair

`weightPairs` counts ordered pairs with weight sum zero or one, allowing
a diagonal pair only for $\varepsilon=-1$. Projection onto the first
index is surjective. For nonzero weight, choose an opposite. For zero
weight, use a different index of weight zero or one. If
$\varepsilon=-1$ the projection cannot be injective. A zero among the
two given small weights pairs with both. If both are one, an index of
weight minus one pairs with both.

Choose a preimage of the prescribed matrix for each pair. Order the
indices by an equivalence with a finite ordinal. Put each preimage in the
first summand of $V\oplus V$ for an upper triangular position and in the
second for a strictly lower triangular position. Applying $T$ in the
chosen summand and reading the position gives a functional that vanishes
on the other vectors. It takes the value one at its own vector, or two
for an allowed diagonal pair. These nonzero evaluations prove linear
independence, bounding the pair count by $2\dim V$. Combined with the
count of the first paragraph, this gives both inequalities of
`WeightPairsStatement`.

The steps are public in the namespace
`Langlands.Endoscopy.Generic.WeightPairs` for other proofs:

- `Good ε w i j`: the weight sum $w_i+w_j$ is zero or one, and $i\neq j$
  or $\varepsilon=-1$;
- `surj`: under the two weight hypotheses of `WeightPairsStatement`, the
  first projection from the good pairs onto the index set is surjective;
- `count`: under the same hypotheses the index set has at most as many
  elements as there are good pairs, and strictly fewer when
  $\varepsilon=-1$;
- `bound`: if every matrix $E_{ij}-\varepsilon E_{ji}$ with weight sum
  zero or one lies in the image of $T$, there are at most $2\dim V$ good
  pairs.

The lemmas `surj` and `count` hold over any field.
