# Comparing the symplectic and even orthogonal block actions

For a signed permutation $a$ matching the blocks and fixing the residual
axes, `gl_intertwine` computes the action of the even orthogonal matrix on
the GL factors, with identity on the residual space. The calculation uses
the split symplectic action `BC.actionStatement` at the same rank.

Let $S$ be the symplectic matrix and $N$ the even orthogonal one. The
formulas for `leading` and `coeff` give $N=S\Delta$, where $\Delta$ is
diagonal with entry $-1$ exactly on the initial columns of flipped axes.
On the opposite columns the two symplectic sign factors cancel.

The function `delta` is constant on each initial block by `BlockMap.Matches`.
It is one on the middle interval and on all opposite blocks. Writing the
Levi element in the cell coordinates of `SplitBC.LeviBlocks` now gives
commutation with $\Delta$ entry by entry. Thus the intertwining equation
for $S$ with trivial residual coordinate remains true for $N$, with the
same pinned block action on the target.
