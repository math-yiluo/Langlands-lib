# Descent of the geometric conjugacy class of an inner transfer

`regularGeometricOrbit` proves [RegularGeometricOrbitStatement](RegularGeometricOrbit.md).
Put $K=\overline F$ and let $s$ be the representative in $J(F)$ chosen by the
strongly regular elliptic class. Write $p=e.\mathrm{point}(z)$ for its transfer
in $G(K)$.

## The orbit over the algebraic closure

The representative belongs to the chosen maximal torus. By
`maximalTorusBaseChange` that torus remains maximal in $J_K$. Its points fix
$s_K$ under conjugation by commutativity. The lemma `torus_orbit` applies
[`exists_isClosed_orbit_of_torus`](../../Endoscopy/Weighted/ToralOrbitZariski.md)
to conjugation, producing a closed subset of $J_K$ whose $K$-points are
exactly the conjugates of $s_K$.

The local group isomorphism in the inner identification gives an actual
isomorphism $J_K\simeq G_K$. The lemma `transfer_compatibility` identifies
its effect on sections over $K$ with the original map on coefficient points
by comparing the two projections of the pullback. Taking the inverse image
under $G_K\to J_K$ gives a closed set $Z\subseteq G_K$ with $K$-points
precisely the conjugates of $p$.

## Descending the closed set

The projection $\pi:G_K\to G$ is integral because $K/F$ is algebraic.
Consequently $W=\pi(Z)$ is closed. To identify the geometric points of $W$,
`lift_fibre` considers a $K$-point $x$ of $G$ and a point $v$ of $G_K$
above its underlying point. Choose a point in the pullback of $x$ and
$\pi$ above $v$ and pass to its residue field $L$. There are two maps
$\operatorname{Spec} L\to\operatorname{Spec} K$, one through the source
of $x$ and the other through $G_K$. Their embeddings of $K$ into $L$
agree on $F$. Using the second embedding as the algebra structure,
`compare_embeddings` restricts the first to an automorphism $\sigma$ of
$K/F$ by normality. The pullback identities now show that $v$ is the
underlying point of the section corresponding to $\sigma x$.

The section $s$ is defined over $F$, so the inner twist identity gives
$\sigma p$ conjugate to $p$ for every $\sigma$. Thus if the point of $x$
lies in $W$, take $v\in Z$ above it. Then $\sigma x$ is conjugate to $p$,
and applying $\sigma^{-1}$ proves the same for $x$. Conversely a conjugate
of $p$ lifts directly to a section with point in $Z$.

Finally take the [reduced induced subscheme](../../AlgebraicGeometry/ReducedSubscheme.md)
cut out by the vanishing ideal of $W$. Its inclusion has range $W$.
`exists_rationalPoint_lift_of_mem_range` lifts a $K$-point lying in this
range, since the inclusion is locally of finite type and $K$ is algebraically
closed. The resulting lift respects the structure map to $\operatorname{Spec} F$
by composition, giving the factorization in the statement.
