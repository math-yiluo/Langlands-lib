# Reading and shuffling the two rectangles

Write an integer $k$ for the twist $\nu^{k-a/2}\rho$. These are internal
combinatorial definitions for the two Tadić multisegments
`tadicMultisegment ρ 2 a ha` and `tadicMultisegment ρ a 2 (by decide)`.
Order the segments by decreasing start and read each in increasing order.
The resulting lists of integers are

$$
  W=(1,\dots,a,\ 0,\dots,a-1),\qquad
  V=(a-1,a,\ a-2,a-1,\ \dots,\ 0,1).
$$

`rows` and `columns` give their zero-based entries. The entry formulas
`rows_entry` and `columns_entry` use the index within a segment plus its
length times its row number. Reflection in the middle of $W$ pairs entries
summing to $a$, by the two cases of its definition.

## Adjacent exchanges

`interleave` gives the positions of the entries of $V$ in the reverse of
$W$, alternating between the first and second runs. It is a permutation
with an inverse obtained by doubling positions in the first run and
doubling the shifted positions in the second run and adding one. An
inversion pairs an odd position $2j+1$ with a later even position $2k$.
Their values in $V$ are $a-j$ and $a-1-k$, so the former exceeds the
latter by at least two.

`reorder_reverse_rows` therefore transfers any property of the reversed
word that is preserved under swapping adjacent entries $x,y$ with
$x+1<y$. The general argument in `reorder` removes an adjacent descent
of the permutation. Such a swap preserves the order of every other pair,
so the gap hypothesis passes to the shorter permutation. Applying the
assumed exchange to the result of induction restores the desired reading.
The induction measure is the inversion count of `GeneralLinear`.

## Uniqueness of a shuffle

For $b$ rows of length $d>0$, number rows by increasing start $j$ and
read each row downwards, starting at $j+d-1$. A shuffle $e$ bijects the
set of row positions with the target positions, strictly increasingly
on each row. If $e(j,0)\ge dj$, induction along that row gives
$e(j,i)\ge dj+i$. The sums of the two sides over all positions agree
because both are bijections. Thus equality holds everywhere
(`shuffle_forced`).

For the reversed $W$ with $(b,d)=(2,a)$ and the reversed $V$ with
$(b,d)=(a,2)$, the value $j+d-1$ cannot appear among the first $dj$
entries. This follows by substituting the two explicit entry formulas.
Consequently, matching just the heads of the decreasing rows suffices
to force the entire shuffle (`rows_shuffle`, `columns_shuffle`). The
lemmas concern words only. Applications to Jacquet modules also require
identifying the factors of their geometric filtrations.
