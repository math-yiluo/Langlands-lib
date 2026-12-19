# Connectedness of the generic equivariant torus

`Langlands.Ngo.Local.freeWeilConnected` proves `FreeWeilConnectedStatement` for a smooth affine group scheme $G$ presented by the fixed Weil functor. The action on the finite free lattice $X$ can be arbitrary.

First work over an algebraically closed field $K$. The number of algebra maps $C\to K$ is at most $\dim_K C=|W|$. The injective orbit map $w\mapsto p\circ\rho(w)$ is therefore surjective. Its injectivity also shows that only the identity fixes $p$.

In `weilFibreComponents`, take the stabilizer homomorphism from the trivial group and the trivial representation on $X$. The coinvariant relations then vanish. If a positive multiple of $x\in X$ lies in their span, it is zero, so freeness over $\mathbb Z$ gives $x=0$. Thus every evaluated character satisfies the neutrality test in `fixedTorusComponents`.

By `weilFibreComponents`, every group homomorphism constant in integral affine families kills the given point. Applying `rationalFamilies` through the presentation of $G$ shows that every rational point of $G$ has trivial component projection. The kernel of this projection is the rational identity subgroup. Now `connectedSpace_of_forall_mem_range` gives connectedness of the underlying scheme.

For general $F$, embed the finite extension $L$ into an algebraic closure $K$ by $\ell$ and extend the point to $K\otimes_F C$ by $a\otimes z\mapsto a\ell(p(z))$. Evaluating its translates on $1\otimes z$ and using injectivity of $\ell$ proves that the orbit map remains injective. Scalar extension preserves the dimension and the nonvanishing of $|W|$. The isomorphism `FixedWeil.baseComparison` presents the base change of $G$, so the algebraically closed case applies. The projection to $G$ is continuous and surjective, and `connectedSpace_of_baseChange` gives the conclusion.
