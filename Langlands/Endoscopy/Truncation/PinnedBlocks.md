# The pinned involution on block subgroups

`Langlands.Endoscopy.Truncation.PinnedBlocksStatement` states that for every
commutative base ring and every natural number $n$ there is an automorphism $e$
of the group scheme $\mathrm{GL}_n$ satisfying `IsPinned` and `ReversesBlocks`.
This module states the result without proving it.

`IsPinned` requires the square of the morphism to be the identity and specifies
its entries in both coordinate systems of `GroupScheme.GeneralLinear`. On a
test scheme the matrix entries lie in its ring of global sections. On an affine
test the second formula uses the test algebra itself. Writing $r(i)=n-1-i$,
both formulas give

$$e(g)_{ij}=(-1)^i (g^{-1})_{r(j),r(i)}(-1)^j.$$

This is conjugation of inverse transpose by the signed antidiagonal
$J_{i,r(i)}=(-1)^i$. Its inverse is its transpose. The source is Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.4, printed p. 18,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
In `agikms-2410-13504-v3`, `2410.13504.tex`, lines 1213–1228, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`,
the bar acts on the entries. Here the coefficient action is the identity,
as in the split case $E=F$. The field formula agrees entrywise with
`Endoscopy.glTwist` for the identity coefficient automorphism.

The extension to rings and the subgroup assertions are derived. Inverse
transpose and conjugation by $J$ commute with change of rings. Squaring gives
conjugation by $J^2=(-1)^{n-1}I$ in positive rank. In rank zero the matrix
group is trivial. For `ReversesBlocks` a cut $a$ separates positions $a$ and
$a+1$ in zero-based indexing. `TwistedAubert.reflect` reverses these cuts and
`Aubert.ActualCutComplex.shape` forms their ordered blocks. The pair
$(r(j),r(i))$ exchanges the block order twice, preserving the block upper
triangular condition when the cuts reverse. It also transports block diagonal
matrices and preserves identity blocks. Inversion preserves each of the three
subgroups. This gives the three inverse-image equalities for parabolic, Levi
and radical on all test schemes. In particular the radical equality is in the
form used for the change of variables on its rational quotient.
