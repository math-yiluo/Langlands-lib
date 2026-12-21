# Lifted conjugators and the local descendant

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12, uses the group of rational components of the full centralizer
in the quotient to describe the orbit of the unipotent part. Conjugation
of the descendant takes place upstairs. `LocalLifts` gives the relation
between these groups for a central extension $q:G\to Q$ of global
$K$-groups, a tuple of components at $S$ and an element $x$ of the
corresponding components of $Q(F_S)$. Write $C_v$ for the full
centralizer of $x_v$ in its component of $Q$.

`localLifts q x` consists of tuples $g$ in the chosen components of
$G(F_S)$ for which $q(g)$ commutes with $x$. The map `localLiftMap`
factors $q$ on this subgroup through $\prod_v C_v(F_v)$. It is a
homomorphism because the inclusion of the centralizer is injective.
Surjectivity follows by lifting through the quotient at each place.
Composing with `localComponentProjection` gives a surjection onto
$\prod_v C_v(F_v)/C_v^\circ(F_v)$.

The kernel is the product of the images of the local descendant points.
Indeed, `mem_descendant_iff_neutral` evaluates the scheme preimage defining
the descendant on the base field. Cancelling the full centralizer inclusion
identifies factorization through the neutral subgroup with membership in
the rational identity subgroup of the centralizer. The result follows
place by place from the kernel computation of `LocalComponents`.

The first isomorphism theorem now gives `localLiftQuotient`. Conjugation
by any lift preserves the kernel by normality and is ordinary conjugation
on the underlying tuple. This constructs an action of the lifts on
points. To pass to components on distributions one must also use
invariance under conjugation by elements of the kernel. No choice of
measure enters the group calculation.
