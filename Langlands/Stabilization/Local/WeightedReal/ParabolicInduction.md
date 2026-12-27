# Parabolic induction of locally finite measures

`ParabolicInductionStatement` concerns the last change of coordinates in James Arthur, *The local behaviour of weighted orbital integrals* (1988), printed p. 255, formula (6.6). It isolates compactness and convergence **after** passing to the Levi and unipotent variables. It applies equally to singular Levi orbital measures once finiteness on compact subsets of the Levi is known.

For a real parabolic with Levi embedding $j$, unipotent radical embedding $i$, origin $z$ and compact subgroup $K$, `RealParabolic.inductionPoint` is

$$
\psi_s(m,n,k)=k^{-1}j(sm)i(n)z\theta(k).
$$

Here $s$ ranges over the real Levi group. In the perturbation formula it is the value of the split exponential. We take the unipotent coordinate immediately after the Levi factor and before the origin. The stability of the radical under the action of the origin allows this choice of coordinate.

The map $(m,n)\mapsto j(m)i(n)$ is a closed embedding. Both the map $(s,m,n,k)\mapsto(s,\psi_s(m,n,k))$ and its fixed-parameter versions $(m,n,k)\mapsto\psi_s(m,n,k)$ are proper. In particular, moving $s$ over a compact set costs only one compact set in the integration variables for each compact test support.

Take a measure $dm$ on the Levi finite on compact sets, and Haar measures $du,dk$ on the radical and the compact subgroup. The image of $(dm\times du)\times dk$ by $\psi_s$ is regular, with the usual integral formula on real continuous compactly supported tests. The multiple integral is continuous in $s$. The separate scalar factors involving the discriminant and the parabolic modulus in (6.6) are outside this assertion. No Haar normalization or change of variables from the original centralizer quotient is asserted here.
