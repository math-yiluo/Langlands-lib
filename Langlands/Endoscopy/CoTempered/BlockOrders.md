# The three block orders for the standard-module diagram

AGIKMS, *Local intertwining relations and co-tempered A-packets*, §6.4,
pp. 110–112 (arXiv:2410.13504v3), orders the summands of the isometry space
in three ways. `MainDiagram.BlockOrders` implements these orders on basis
coordinates. Write $b_i$ for the real exponent and $a_i=-1,0,1$ for the
summands in $V_+,W_0,V_-$, respectively. Repetition of a pair of labels
allows a summand to have arbitrary dimension.

## Integer labels and inversions

`rank` sends $x$ to the number of coordinates of exponent strictly above
$x$ minus the number strictly above $-x$. This gives an odd function with
values in $[-n,n]$. It is strictly decreasing on the exponents that occur.
Indeed, when $b_j<b_i$, the first count gains at least coordinate $i$ in
passing from $b_i$ to $b_j$, and the second count cannot increase.

For $q_i=\operatorname{rank}(b_i)$, the three labels in source, middle and
bottom order are

$$
3q_i+a_i,\qquad (2n+1)a_i+q_i,\qquad (2n+1)a_i-q_i.
$$

`sorted_lt`, `middle_lt` and `bottom_lt` prove the exact strict order
comparisons. The coefficients separate consecutive primary labels even at
the extreme secondary labels. `dual` shows that all four labels negate
under simultaneous negation of exponent and wing. In particular zero
exponents require no exception. `reorder_inversion` identifies the pairs
crossing from the source to the middle by $b_i>b_j$ and $a_i>a_j$.
`long_inversion` identifies those crossing on the long step by $b_i>b_j$
and $a_i=a_j$. Both follow by combining the strict comparisons.

## The radical calculation

`Matches s t A` means that nonzero entries of the matrix $A$ send a
source label to the same target label. `transport_iff` assumes this for
the matrix and its inverse in opposite directions. Expanding the matrix
product, every contributing summand at a pair of target indices reads the
corresponding source blocks. Comparing to zero below the diagonal and to
the identity on the diagonal transports the two radical conditions.
Conjugating back gives the reverse implication.

`flags` constructs `ReorderingFlags` for a closed matrix realization with
coordinates ordered by the source flag. It uses the indicated block
preimages for the parabolic and radicals and a change of coordinates for
the Weyl representative matching middle labels with the target's monotone
labels. `formCell` supplies the coarse cell condition for a fixed form
group with a Gram matrix and inverse pairing opposite exponents, subject
to the indicated auxiliary subgroup conditions. `unitaryCell` obtains it
for the quasi-split unitary group from reversal symmetry and the field
involution. These use `IsFormGroup.factorClosed_cell` and
`QuasiSplitUnitary.fixedCellFactors`. Choosing the two bases, identifying
the actual subgroup preimages, and evaluating the normalized integral
are separate inputs to an application.
