# Proof of the trace-power criterion for regular slices

`Langlands.Endoscopy.Tempered.tracePowerSlices` proves
`TracePowerSlicesStatement`.

Apply `tracePowerFrame` to obtain the continuous family $C_w$ of weighted
power coordinates. At every $x_r$ this supplies an injective frame,
a description of the nearby centralizers and the surjective strict
derivative of $\chi$ with kernel equal to the commutator image.

The invariant is continuous by continuity of powers and the trace. Powers
of a conjugate are conjugates of powers, and $u_j$ commutes with $\rho(g)$.
Thus each weighted power transforms by conjugation. Cyclicity of $t$ gives
invariance of $\chi$, and the formula for $i(C_w(z))$ and injectivity of $i$
give equivariance of $C$. Under multiplication by $d\in F^\times$, the
coordinates of $\chi$ scale by $d^{k_j+1}$ and the frame vectors by $d^{k_j}$.

Now `homogeneousRay` gives the limiting invariant at the compensated points,
the fibers along the square ray, and the linear changes of coordinates with
the required neighborhood bounds and determinants. Rewrite the determinant
using the dimension hypothesis. Taking $C$ in the given density formulas
supplies the stabilizer masses. Apply `adjointSlices` with these data and
the incidence weight hypothesis.
