# Ascent cuts of a whole double coset

Let $B$ be a block shape and $w$ a minimal representative for the pair
$(B,B)$. Write $D$ for the cuts of $B$. The finite set `ascentCuts B w`
is $D\setminus\operatorname{Des}(w^{-1})$. By the inverse descent criterion
`TypeASolomon.inverseIncreasing_iff`, these are exactly the cuts whose
erasure in the target preserves minimality. The order condition in the
source is unchanged.

## When there is no ascent cut

Suppose `whole w` holds, so conjugation by $w$ takes the source block
Weyl group into the target block Weyl group. By
`WholeTarget.wholeTarget_iff_interval`, $w$ sends uncut source edges to
adjacent increasing pairs, and $D$ is contained in `allowedCuts B w.val`,
the complement of the image edges. By `allowedCuts_card` both sets have
cardinality equal to the number of blocks minus one, hence they agree.

If `ascentCuts B w` is empty, every edge outside
$\operatorname{Des}(w^{-1})$ is outside $D$ and thus is the image of an
uncut source edge. This is the criterion of `TypeASolomon.eq_reversal`.
The sorting permutation is identified in
`TypeASolomon.reversal_eq_reversePermutation_symm`, giving
$w=B.\mathrm{reversePermutation}^{-1}$. When $B$ is symmetric the reversal
permutation is its own inverse, so the orbit is the open orbit represented
by `B.reverseMatrix`.

## Stabilizers after erasing a cut

Let $P$ be the original parabolic, let $Q$ be the parabolic of a shape $C$
for which $w$ is still minimal for $(B,C)$, and write $a$ for its permutation
matrix. Take $q\in Q$ with $a^{-1}qa\in P$. Consider an entry $q_{rs}$
with the $B$-block of $s$ strictly before the $B$-block of $r$. Then $s<r$.
If their $C$-blocks differ, $q_{rs}=0$ by membership in $Q$. Otherwise
minimality gives $w^{-1}s < w^{-1}r$. Their source $B$-blocks are distinct
since `TypeASolomon.intersection_eq_iff` and wholeness imply that points
in a common source block have images in a common target $B$-block.
Thus the entry of $a^{-1}qa$ at $(w^{-1}r,w^{-1}s)$ vanishes. By the
permutation conjugation formula this is $q_{rs}$. All the required entries
vanish, proving $Q\cap aPa^{-1}\subseteq P$.

`whole_ascent` combines the two arguments. For a symmetric shape and a
whole representative, either its orbit lies in the open orbit or erasing
one ascent cut gives the stated minimality and stabilizer inclusion.
