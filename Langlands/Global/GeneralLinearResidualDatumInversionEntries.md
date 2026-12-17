# Inversion support of the first jumps

Let $w$ take a source slot to its target position. The set
`dominantInversions L w` consists of the pairs $j<h$ with $L_j=L_h$ and
$w(h)<w(j)$. This is the intersection of `dominantPairs` with
`permutationInversions`. For the $i$-th Gram term use `C.weylSlot hc i`,
the inverse of the permutation reading the target array in source slots.

`IsInversionNumerator` asks for the analogue of `IsDominantNumerator` with
only these factors in the clearing product of each coefficient. This is
the choice of possible poles suggested by the inversion product in
`blockWeylNormalizingScalar`. The estimates and the clearing identity are
hypotheses here.

`IsInversionNumerator.complete` multiplies the $i$-th numerator by the
factors omitted from the common product. Each such factor is bounded by
$3(1+\|s\|)$, and the number of factors is at most the size of
`dominantPairs`. Thus holomorphy and the common polynomial estimate pass
to the enlarged clearing.

On the isolated wall $s_j-s_h=1$, a term with $w(j)<w(h)$ has a zero
factor in this extra product. For $w(h)<w(j)$ all the extra factors are
nonzero and cancel with the cofactor in `dominantResidue`, leaving
`inversionResidue`, the original inversion numerator divided by its own
product with the pair $(j,h)$ deleted. Applying this calculation to
`IsDominantNumerator.dominantEntry_eq_sum` gives
`IsInversionNumerator.dominantEntry_eq_sum`. It restricts the integral
sum to the permutations reversing the selected pair and leaves the
Laplace weights and Weyl tests unchanged.
