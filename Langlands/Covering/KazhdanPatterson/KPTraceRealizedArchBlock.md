# The trace of an archimedean block along a splitting

Fix trace cover data $C$ for rank $r+1$. Write $B$ for the product of the
archimedean covers, $M$ for the infinite linear group, $d$ for the second
block map into the adelic cover and $q$ for `kpArchBlockProjection`.
Take a continuous homomorphic lift $j$ of the infinite inclusion. Such a
lift exists over a totally complex field by `exists_complexBlockSection`,
using the complex case of `KPTraceInfiniteSection`.

For a smooth compact kernel $g$ on $M$, the condition `ArchBlockPullback`
on a family of local functions $F$ is that, whenever $d(y)=\mathrm{inl}(z)j(q(y))$,

$$
 b(y)\varepsilon(z)=g(q(y)),\qquad b(y)=\prod_{i\mid\infty} F_i(y_i).
$$

Let $\alpha$ be a Haar measure on $B$, using Borel measurable structures
on both groups. For a finite right invariant quotient measure and a
genuine discrete automorphic summand $X$, `realizedArchBlock` gives an
irreducible unitary representation $\tau$ of $M$ on a complex Hilbert
space and trace-class operators $Z(g)$ integrated against $q_*\alpha$.
For every continuous family $F$ satisfying the pullback condition,
$\operatorname{tr}Z(g)$ is an `ArchBlockValue` on $X$ for $F$ and $\alpha$.
The representation and operators work simultaneously for all such tests.

## Proof

Apply `kpGenuineArchimedeanFactor` to find a closed irreducible subspace
$W$ for the pure archimedean subgroup, with a common level away from a
finite set. Restrict the action $R$ on $X$ along $j$. Orbit continuity and
unitarity give a unitary action, which restricts to $W$. As in
`KPTraceInfiniteFactor`, every element of the pure subgroup differs from a
section value by a coefficient, since their projections agree. Genuineness
makes this coefficient act by a scalar. Hence every closed invariant
subspace for the section action is invariant for the pure subgroup. This
proves irreducibility on $W$.

`kpArchBlockProjection_spec` gives a Haar measure $q_*\alpha$ and
`archimedeanUnitaryTraceClass` supplies the operators $Z(g)$. The pullback
condition and nonvanishing of the coefficient character put the closed
support of $b$ inside the compact inverse image of the closed support of
$g$. Thus $b$ is integrable. Commute inclusion of $W$ in $X$ with the
vector integral for $Z(g)$ and use the pushforward integral formula.
For each $y$, `kpSecondBlock_eq_coefficient` supplies $z$ as above. On
$W$ the integrand becomes

$$
 g(q(y))R(j(q(y)))w=b(y)R(d(y))w.
$$

This is the integral in `HasKPArchBlockTrace`, and the common level on
$W$ supplies the remaining condition in `ArchBlockValue`.
