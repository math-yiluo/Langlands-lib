# Coherent square denominators for chamber scalars

`PhaseQuotient S g f` means that on $S$, $f$ is a quotient of two
ordinary polynomials in the phase of $g$, both nonzero there. `TorusUnit S f`
means that $f$ agrees on $S$ with a quotient of two Laurent polynomials,
both nonzero everywhere on the real torus.

`ChamberFactorsStatement` is a scalar reduction for clearing standard
operators on a simultaneous return eigenspace. Take the chambers of a
root set on a Levi space and identify the space linearly with the real
span of a full lattice. Suppose the chamber scalars $b_P$ on a dense
subset $S$ of the real torus have the following properties.

* The base scalar is a nonzero constant.
* For each $P$, $b_P=k_P|b_P|$ and $1\le C_P|b_P|$ on $S$, for constants
  $k_P\ne 0$ and $C_P$.
* For adjacent chambers the ratio is a `PhaseQuotient` in the phase
  of any generator of the lattice on the normal line to the wall.

Then each root $\beta$ can be assigned a lattice vector $g_\beta$ on
its restricted root line and a polynomial $d_\beta$ nonvanishing on the
corresponding phases of $S$. With
\[
 D_P(s)=\prod_{\beta\in P} d_\beta(\operatorname{phase}(g_\beta,s)),
\]
$D_P^2 b_P$ is a `TorusUnit` for every $P$. The same assignments are
used for all chambers. The square accommodates operator estimates in
which squared norms are bounded by multiples of $|b_P|$.
