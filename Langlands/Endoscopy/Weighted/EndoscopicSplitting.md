# Endoscopic splitting and removal of places

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 14.18 (pp. 127–128), Lemma 16.14
(p. 154) and Lemma 16.15 (p. 155), uses elliptic Levi parameters,
endoscopic splitting and cancellation on a partition. This module
derives (16.2.4) and the cancellation step from ordinary splitting and
fixed-centre hypotheses.

`LeviCoset` uses `StableRows` for a finite coroot system $D$ with initial
induced Levi roots $M$. A point $s$ and a subgroup $Y$ of finite index in
$Z_M$ specify a coset $sY$ in this fixed centre. The reference subgroups
$Z_L^0$ in the faces of the rows are subgroups of $Y$ decreasing with $L$.
The root sets increase with $L$. For a nonzero determinant $d(L,A,B)$
we require

$$Z_A^0 Z_B^0=Y,\qquad [Z_A^0\cap Z_B^0:Z_L^0]<\infty.$$

At $L$ the parameters are classes in $sY/Z_L^0$. The induced node $R_q$
keeps the roots of the face on whose coroots a representative evaluates
to one. The reference subgroup lies in its fixed centre, and the
ellipticity test is finiteness of $[Z_{R_q}:Z_L^0]$. Each elliptic class
lies in the image of such a centre in the quotient. The finite union over
possible root subsets proves finiteness of the elliptic set. `Admitted`
requires these starting nodes to belong to the specified families.

The proof of `splitPair` uses the compatibility of restriction of classes
with cutting root sets. Each pair of elliptic restrictions lifts by the
product condition. The lift is elliptic since the two restricted centre
indices and the original intersection index are finite. Applying the
centre condition of `StableRows` at this node gives the induced product
condition for that pair. This also handles pairs with several lifts.

`endoscopic` expands stable subtraction for the input $J$ as

$$E_V(L)=\sum_q [Z_M:Y][Z_{R_q}:Z_L^0]^{-1}S_V(R_q).$$

Given `StableRows.Ordinary` for $J$, `splitsOn` proves

$$E_V(L)=\sum_{A,B}d(L,A,B)E_{V_1}(A)E_{V_2}(B).$$

Indeed `StableRows.stable` expands the stable value at each node. For
nonzero determinant `stableTerm_node` identifies the corrected term with
`SplitPair.term`, including vanishing for nonelliptic restrictions.
Interchanging the finite sums and applying `SplitPair.factor` gives the
formula.

Finally `peel` compares $E$ with a second family $K$ obeying ordinary
splitting. Assuming equality on the whole and removed sets in every row
and $K_{V_2}(\bot)\ne0$, it gives equality on the retained set. It uses
`peeling` with both kernels equal to the determinant and multiplier one,
so the only surviving difference in the induction is the one at $(L,\bot)$.
