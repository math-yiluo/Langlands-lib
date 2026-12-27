# Identity components and the degree-zero lattice

For a root datum action $m$, let $p:Y\to C$ denote projection to
integral cocharacter coinvariants. Put $Y^1=\ker(\deg\circ p)$
(`degreeZero`). Every lattice $L$ between $\ker p$ and $Y^1$ has
saturation $Y^1$. Indeed the degree target is torsion-free, so if a
positive multiple of $y$ belongs to $L$, then $y$ has degree zero.
Conversely $p(y)$ then belongs to the finite kernel of degree. Its order
gives a positive multiple of $y$ in $\ker p$.

For any surjection of abelian groups out of $Y$, a complex character
annihilates its kernel exactly when it descends to the target. The proof
uses the linear isomorphism of the quotient by the kernel with the
target. For $p$, `characterEquiv` therefore identifies the fixed torus
with the annihilator of $\ker p$. The same argument with `centerEquiv`
identifies the fixed centre for a root set $S$ with the annihilator of
the kernel of `corootProject`.

By `dualNeutral_latticeAnnihilator`, taking the identity component in the
evaluation topology amounts to saturating the defining lattice. Hence
`dualNeutral_fixed` gives the annihilator of $Y^1$. If the projected
$S$-coroots generate a subgroup of degree zero, the kernel of
`corootProject` is another intermediate lattice as above. This gives
`dualNeutral_center`, equality of the two identity components.

By `fixedComponent_eq_iff`, the kernel of the component map is the
subgroup of the fixed torus annihilating $Y^1$. Thus the relative index
of the identity component in the fixed torus is the order of the
component group. `degreeDuality` and finite abelian group duality over
$\mathbb C$ identify this order with $|\ker\deg|$.
