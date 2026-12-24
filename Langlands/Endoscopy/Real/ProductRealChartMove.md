# Orthogonal conjugators in an elliptic chart

Fix a complex elliptic chart $E$ and the degree identification `hn`. Write $R(t)$ for `chartRotation hn E t`. If the denominator at $t$ is nonzero, `soConjugate_chartRotation_iff` gives

$$
  R(t)\sim_{\mathrm{SO}(\mathbf C)}R(u)
  \quad\Longleftrightarrow\quad
  \exists p,\quad \operatorname{flips}(p)=1\quad\text{and}\quad t=\operatorname{act}(p,u).
$$

Here `flips` records the parity of the axis exchanges alone. A permutation of whole planes has determinant one.

`chartSplit` identifies the quadratic space in the chart with the split model by matching the hyperbolic pairs. The two formulas for the pairings give the isometry. Transporting `pairMove` along this map gives `chartMove`, of determinant `flips p` by conjugation invariance and `det_pairMove`. In the coordinates of `pairCoordinates`, rotation scales the two axes of plane $i$ by $t_i$ and $t_i^{-1}$. The move sends this plane to $\sigma_p(i)$, exchanging the two axes according to the bit at $i$. With $t=\operatorname{act}(p,u)$ the two actions therefore satisfy $M_pR(t)=R(u)M_p$ (`chartMove_intertwines`). This gives a special orthogonal conjugator when the flip parity is even.

Conversely, given a special orthogonal conjugator $g$, recover a signed permutation $p$ by `move_of_rotation`. If no coordinate is self-inverse then $M_p^{-1}g$ centralizes $R(t)$, so `rotation_centralizer_det` forces $M_p$ to have determinant one. In the remaining case, if the parity is odd, change the bit at a self-inverse source coordinate. The relation between the lists is unchanged by `act_toggle_of_inv`, and `flips_toggle` reverses the sign. This accounts for regular points with eigenvalue $1$ or $-1$.

The conjugacy here is over the complex numbers, using the same chart on both sides. No assertion about the real Weyl group is needed.
