# Ideals over products of fields

These algebraic observations allow many field-valued points of a parameter of
closed subschemes to be treated as a single family.

For an arbitrary product $R=\prod_i K_i$ of fields, `flat_pi_fields` proves
that all $R$-modules are flat. For a relation $\sum f_jx_j=0$, choose a column
$g$ with $(fg)f=f$, regarding $f$ as a row. In each field take the reciprocal
of one nonzero entry in its position and zeros elsewhere, or the zero column
for a zero row. Then $(1-gf)x=x$ and $f(1-gf)=0$, as required by the equational
criterion for flatness.

For `exists_fg_ideal_pi`, suppose $A$ surjects onto $R$, $B$ is a finite
$A$-algebra, and compatible surjections $B\to C_i$ to $K_i$-algebras are given.
For any ideals $I_i$ of $C_i$, there is one finitely generated ideal of $B$
whose extension to each $C_i$ equals $I_i$.

Choose finitely many module generators $v_j$ of $B$. Their images span each
$C_i$ over $K_i$. Expressing an arbitrary family of elements of the $C_i$ in
these images and lifting each family of coefficients to $A$ gives a simultaneous
lift to $B$. Apply this to the projections of the $v_j$ onto $I_i$ under a
choice of linear retractions. The lifts generate the desired ideal, since the
projections span $I_i$ even as a vector space.
