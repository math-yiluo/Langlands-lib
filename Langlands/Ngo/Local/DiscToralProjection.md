# Descent of toral components of Borel tangent vectors

`Langlands.Ngo.Local.DiscToralProjectionStatement` concerns a split pinned
group over a field $k$. Write $T$ for its torus, $P$ for the positive Borel
and $U$ for the unipotent subgroup contracted by the positive cocharacter.
Lie vectors over a $k$-algebra are identity tangent points over dual numbers.

For any $k$-algebra $A$, a Lie vector $y$ of the group belongs to
$\operatorname{Lie}P(A)$ if and only if there exists a unique
$z\in\operatorname{Lie}T(A)$ such that $y-z\in\operatorname{Lie}U(A)$,
where the subtraction uses the inclusion of the torus.
If $A\to B$ is injective and $y_B-\xi$ lies in $\operatorname{Lie}U(B)$
for a toral vector $\xi$, there exists such a $z$ over $A$ mapping to $\xi$.

This is a consequence of the dynamic description of a Borel and the
closedness of its inclusion. The motivation comes from the fixed flag
problem in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7,
pp. 46–47. For an integral ring inside a splitting field, the second clause
ensures that a toral vector expressible as an integral vector plus a positive
unipotent vector is integral. The statement concerns this algebraic step.
