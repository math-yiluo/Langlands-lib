# The fixed group preserves grades and splits them by cocharacter weights

Let $a$ be an automorphic action of $\mu_m$ on an affine group $G$ over a
field $k$, and suppose $j:C\to G$ represents the fixed subgroup, with $C$
smooth affine. Write $C^\circ$ for its identity component. The
[grade](GradedNilpotentRaising.md) $V_r$ is the weight space in
$\operatorname{Lie}(G)$ for the differential of $a$ and the character
$\zeta\mapsto\zeta^r$. Both the grade and the adjoint weight spaces are
defined by their action over all coefficient algebras.

`grade_stable` proves that $\operatorname{Ad}(j(u))$ preserves $V_r$ for
$u\in C^\circ(k)$, with the inclusion into $C$ understood. If $G$ is locally
of finite type, `grade_graded` proves that for any cocharacter $\chi$ of
$C^\circ$, the adjoint weights of $j\circ\chi$ satisfy

$$
V_r\subseteq\sum_{n\in\mathbb Z}(V_r\cap\mathfrak g_n).
$$

The reverse inclusion is automatic. In particular these results provide
the stability and grading conditions for the weight-two specialization of
the [triangular orbit criterion](TriangularOrbit.md).

## Commutation on all test algebras

The argument works first for any automorphic action. For a point $g$ in the
fixed subgroup, `FixedAction.commute` compares the two composites of its
adjoint operator with a differential of the action. It evaluates both on
dual numbers. The action respects multiplication and inverses, and fixes the
constant extension of $g$ by the definition of the fixed subgroup. Therefore
it commutes with conjugation. By naturality under scalar extension, conjugation
by a fixed rational point preserves each differential weight space. The
representation of the fixed subgroup puts the points of $C^\circ$ in this
situation.

## Projection to individual weights

The argument uses [universal weight projections](../../GroupScheme/Torus/CentralWeightStability.md)
and the [split torus weight decomposition](../../GroupScheme/Torus/WeightDecomposition.md).
Consider a split torus with fixed image. Over an arbitrary $k$-algebra $A$,
its universal point acts over the group algebra of the character lattice
with coefficients in $A$. By commutation at this point and naturality of
the differential, each differential operator preserves the universal
weights over $A$ (`FixedAction.preserve`).

`FixedAction.project` treats any additive operator preserving those weights.
On the extension of a pure weight vector, projection after the operator
agrees with applying the operator to the extension of the corresponding
ground-field coefficient. Both sides are the image of the vector for the
matching weight and zero otherwise. Induction over the sum of ground-field
weight spaces gives the equality for every vector.

Apply the equality twice to the defining equation of a grade, once with
the differential operator and once with multiplication by the character
value. Each ground-field coefficient then satisfies the grade equation
over every $A$. Summing the coefficients recovers the original vector.
Finally the split rank-one parametrization of $\mathbb G_m$ and surjectivity
of the power character map give the integer-indexed result. Using the
universal point keeps the weights distinct even when $k$ is finite.
