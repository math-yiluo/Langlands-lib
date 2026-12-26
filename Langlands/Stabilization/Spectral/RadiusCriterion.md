# Absolute convergence at one radius

`RadiusCriterionStatement` is a derived criterion for the sum in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It combines the fixed-character Hecke support
estimate, the proper-Levi trace formula and absolute summation over a
partition.

Fix a proper family and its realization, a height slice, a Cartan frame
and a radius $t$. Assume relative rank one (`HasOneSimpleRoot`) or the
canonical discrete trace-class property for each inducing Levi. Take a
restricted integrable tensor at an adelic level whose outside subgroup is
preserved by the twist and lies in the kernel of $\omega$.

Index the height-zero coefficients $I_i$ by invariant pairs
$i=(\nu,c^V)$ of radius $t$, using `heckeLabel` to extend the spherical
values by zero. Let $M_i$ be the integral of the trace of `mainOp`.
Let $R_i$ be the sum `orbitSum` of the proper fibre traces weighted by
orbit sizes and Arthur weights. Then
$$
I_i=M_i+R_i,\qquad \sum_i |R_i|<\infty .
$$
For each $\nu$, only finitely many $M_i$ in its fibre are nonzero, and
the full coefficients in that fibre are absolutely summable.

Consequently absolute summability of the $I_i$ over all pairs is equivalent
to summability over $\nu$ of the finite masses
$$
m(\nu)=\sum_{i\,:\,\nu_i=\nu}|M_i|.
$$
Under this last condition, the pair sum and the iterated sum obtained by
first summing within each fibre both give `atRadius` on the image of all
Hecke pairs. The reference label used to assemble the proper terms in
`atRadius` is arbitrary. The criterion leaves summability of $m$ over
different infinitesimal characters open.
