# Proof of the fixed torus factorization

`fixedTorusFactor` works over an algebraically closed field in all characteristics.
Write $c$ for the simple root projection on points expressed in the coordinates
of the split torus indexed by the simple roots. The coordinate identity for
`rootScalingProjection` identifies $c_i(x)$ with evaluation of the corresponding
simple root at $x$. For each $j$, the inverse permutation of the pinning gives
an $i$ with $c_j(f(x))=c_i(x)$ for every $x$.

Choose a function $R$ on the units of the field with $R(z)^n=z$. This uses
algebraic closedness and $n>0$. Lift the tuple $j\mapsto R(c_j(t))$ to $u$
under $c$. The simple root projection is fppf, and both split tori are smooth,
so `Lie.exists_rational_lift_of_mem_range` gives a rational lift. Since $t$ is
fixed, $c_i(t)=c_j(t)$ for the indices above. Induction on $m$ gives
$c_j(f^m(u))=R(c_j(t))$. Multiplying for $0\le m<n$ recovers $c_j(t)$.

The ratio of $t$ to this product of translates therefore lifts to the kernel
of the simple root projection. `rootScalingProjection_kernel_central` applied
to the lift shows that its image commutes with every point of the group.
