# Matching rational base points and their centralizers over an extension

Let $E/F$ be a field extension and $i:M_E\simeq N$ an isomorphism between affine group schemes over $E$. Write $i_*x$ for `scalarLie i x`, the image of a rational Lie vector $x$ of $M$ after extension and differentiation.

## Changing the comparison

A prescribed base point $y$ may only be rationally conjugate to $i_*x$. If $y=\operatorname{Ad}(n)i_*x$ for $n\in N(E)$, `conjugated` replaces $i$ by $i'=\operatorname{Int}(n)\circ i$. The equality $i'_*x=y$ follows from functoriality of the differential and the formula for the differential of an inner automorphism. The constant point of the section $n$ on the coefficient algebra is exactly the point used to define the rational adjoint action. For any other vector $v$ and $m\in N(E)$, the action law then gives
$$
\operatorname{Ad}(mn^{-1})i'_*v=\operatorname{Ad}(m)i_*v.
$$
Thus the adjustment preserves the specified target representatives when one also adjusts their conjugators.

## The centralizer square

Suppose now $i_*x=y$, with $M$ locally of finite type. Suppose $r:T\to M$ and $s:U\to N$ represent the respective Lie element centralizers, with $T,U$ commutative and $T$ affine. Then `scalarCentralizer` gives an isomorphism $a:T_E\simeq U$. The identity in `scalarCentralizer_hom_comp` is
$$
s\circ a=i\circ r_E.
$$
Indeed, formation of the represented Lie element centralizer commutes with extension of the field. The inverse image under $i$ of the stabilizer functor of $y$ is the stabilizer of the extended vector $x_E$ by naturality of the adjoint action. Uniqueness of representatives of this subgroup functor gives the isomorphism and its compatibility with the inclusions. The underlying group isomorphism lifts directly to commutative group schemes. The construction applies in particular to torus centralizers and uses no splitting choices.
