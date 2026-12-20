# Ordinary splitting on a Levi interval

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, p. 154, Lemma 16.14, formula (16.2.2), gives
ordinary splitting on a partition of places. `OrdinarySplittingStatement`
is the implication from the two separate parabolic descents and the
product integral description to that identity at every intermediate
Levi. It leaves the geometric hypotheses explicit.

Fix the bottom Levi $M$, a finite partially ordered set of Levis above
it and their distinct flats $a_A$ in one Euclidean space. At level $L$,
`LeviRootRow` specifies a root set $R_L$ for which $a_M$ is a Levi
space, the central space is $a_L$, and the Levi spaces contained in
$a_M$ are exactly $a_A$ for $A\le L$. The lemma `coeff` identifies
Arthur's spectral coefficient with `LeviSpaces.d` on the interval by
substituting the central space. The lemma `sum` reindexes by injectivity
of the flats, extends both sums by zero outside the interval, and uses
the comparison of the summands only at pairs of nonzero coefficient.

For each $L$, take admissible blocks $B_L,C_L$ for the two parts
$V_1,V_2$ of the partition. Assume that $J_{V_1\cup V_2}^L$ is the
integral on the product classes with the two heights added before
projection. The two `Descends` hypotheses identify the face integral
of $B_L$ with $J_{V_1}^A$ and that of $C_L$ with $J_{V_2}^A$ for any
face with space $a_A$. Each identification involves a single set of
places. Neither involves a sum over Levi pairs. In the orbital integral
application these are constant-term calculations for the unit function.
The conclusion `SplitsOn` is

$$
 J_{V_1\cup V_2}^L=\sum_{A,B}d_M^L(A,B)J_{V_1}^A J_{V_2}^B.
$$

`HeightBlock.total_split` computes the integrated sum in flat indices.
The selected faces at a surviving pair have the requisite spaces by
`SplittingFaces.faces`. This module states the combined implication.
It does not establish the parabolic descent or the geometric realization
of the root rows for a given unramified group.
