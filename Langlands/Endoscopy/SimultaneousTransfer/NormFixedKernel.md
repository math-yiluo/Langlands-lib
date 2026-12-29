# Fixed points in the kernel of a torus norm

In a `NormChart`, write $a$ for the automorphism of the pinned source
torus $T$ and $\xi$ for the norm on points. `NormChart.fixedKernel` is
the image in the source group of
$$\{s\in T(K)\mid \xi(s)=1,\ a(s)=s\}.$$
This set measures the possible differences of two centralizer coordinates
with the same norm. It is an auxiliary construction for the matching
relation of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, I.2.4 (pp. 34–35) and its use in I.4.11(i) (pp. 95–96).

`finite_fixedKernel` assumes that some positive power of the source twist
is inner. By the torus power calculation in `NormParametersProof`, some
positive iterate of the adjusted twist acts by conjugation by a torus
point. Restricting to $T$ therefore gives $a^k=1$ for some $k>0$.
Write $s=t a(t)^{-1}$ using the kernel identity of the chart. Since $s$
is fixed, induction gives $s^n a^n(t)=t$, hence $s^k=1$. The split torus
has only finitely many such roots, and taking the image preserves finiteness.

`fixed_coordinate` transports a centralizer element into the chart by
conjugation. When it has a torus coordinate, the fixed point description
of the centralizer and the square for the torus inclusion show that the
coordinate is fixed by $a$. Finally `mul_inv_mem_fixedKernel` uses the
homomorphism laws to place the quotient of two fixed coordinates of equal
norm in the specified image.
