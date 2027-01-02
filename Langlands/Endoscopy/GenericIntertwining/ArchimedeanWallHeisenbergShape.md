# The three entries of a unitary Heisenberg Lie algebra

In the ordered triple $(i,j,i^*)$ with reversal $k\mapsto k^*$ and $j^*=j$, `Triple.support` selects the three strictly upper triangular positions in that order. The indices need not be increasing. `mem_range_upper` identifies the range of the real linear logarithm `upper` with the unitary Lie matrices vanishing outside this support. This coordinate description comes from the signed corner embedding and the monomial form equation in `ClassicalForm.unitaryLie`.

The push into the ambient matrix vanishes outside the indicated rows and columns. Inspecting the nine entries within them shows that a nonzero entry in either adjacent position requires a nonzero complex coordinate, and a nonzero corner entry requires a nonzero real coordinate (`upper_positions`). Exponentiating every real multiple via `exp_upper` proves Lie membership.

Conversely, the two signs attached to $i$ and $i^*$ agree. Thus the unitary Lie equation makes $X_{i,i^*}$ purely imaginary. For $c$ the last column sign and $r=\sqrt{2}/2$, take

$$z=\overline{X_{i,j}/(-r)},\qquad t=-\operatorname{Im}(X_{i,i^*})\operatorname{Re}(c).$$

The formulas for `upper_plane` and `upper_line`, together with $c=\pm1$, give equality in these two positions. Subtract the resulting logarithm from $X$. The unitary Lie equation at $(j,i^*)$ forces the remaining entry of the difference to vanish because its $(i,j)$ entry is zero. Both matrices vanish elsewhere by support.
