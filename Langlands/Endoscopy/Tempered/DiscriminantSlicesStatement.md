# Regular slices with self-dual centralizer measures

`Langlands.Endoscopy.Tempered.DiscriminantSlicesStatement` is a derived
criterion for the local orbital comparison in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It concludes `OrbitRow.RegularSlices` for a nonempty row of representatives
$X_j$ covering one invariant fiber. The regular distributions in the germ
are the orbital integrals at points $x_r$. Each list is disjoint up to
conjugacy, and each $x_r$ is conjugate to its square dilation by $s^2$,
where $|s|<1$.

Use a linear embedding into a finite-dimensional normed algebra, a group
embedding by an injective monoid homomorphism, and an exponential chart
on an ultrametric space $Y$. The action is conjugation, $d_y$ acts by
commutator, and the nondegenerate pairing $\beta$ arises from a cyclic
trace. The ambient additive measure $dy$ is self-dual for $\beta$ and
$\psi$. The continuous invariant $\chi$ has fibers respected by scaling.
At each $x_r$ it has a surjective strict derivative with kernel the range
of $d_{x_r}$. A continuous equivariant family $C_y:F^J\to Y$ scales by
column degrees $k_i$. It is injective at each $x_r$ and spans the
centralizers nearby. Assume the regular dimension of the germ equals
$2\sum_i k_i$ and the rank of each $d_{x_r}$.

For each $x_r$ take a compact open additive subgroup $L$ with
$d_{x_r}^{-1}(L^\perp)=L+\ker d_{x_r}$, using the annihilator for
$\psi\circ\beta$. The frame mass at $x_r$ for the common coordinate Haar
measure $db$ is assumed to be the nonzero ratio
$dy(L)/db(C_{x_r}^{-1}L)$.

For each pair with $x_r$ in the closure of the conjugates of
$(s^2)^n X_j$, $n\ge0$, assume the determinant $D_j$ of $d_{X_j}$ modulo
its kernel is nonzero. Require self-dual mass one on that kernel and
weight $\Delta_r\sqrt{|D_j|_F}$, with the residue-normalized absolute
value. These assumptions include the residual factor comparison at
incidences. The criterion derives the regular slices with coefficients
$\Delta_r$ without assuming that $C_{X_j}$ is a frame for every term.
