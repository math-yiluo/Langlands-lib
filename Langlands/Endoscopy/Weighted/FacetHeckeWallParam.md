# Recovering a wall parameter from the filtrations

The arguments here are internal consequences of the definitions in
`FacetIwahoriHecke` and finiteness of the grades in `FacetFiniteGradeProof`.
For a wall $H$ and $v\in H$, the set `wallGrade` is independent of the
choice of $v$ by `Transport.wallGrade_eq`. Indeed, on every nonzero root
coordinate the root is constant on $H$, so the equations defining the grade
agree. Thus `wallParam_eq_sqrt` computes the square root at any such point.

Assume the minimal roots are constant on the positions and the residue
field is finite. Intersect the depth-zero filtrations at level zero over
all $y\in H$. Applying the inequalities at $y$ and $2v-y$ shows that
the root coordinates of a vector in the intersection can only occur for
roots constant on $H$. Keeping only the toral and minimal-root coordinates
is a projection on the grade, since transport permutes the minimal roots.
Addition gives a bijection from the product of this central part and the
wall grade to the intersection. The central part is independent of the
position, and its cardinality is finite and positive.

`Transport.wallParam_image` now follows. For a permutation taking $H$ to
a wall and a family of grade equivalences at $v$ satisfying `Sends`, the
depth-zero equivalence identifies the two intersections. Cancel the common
central cardinality and take square roots to get equality of the parameters.
