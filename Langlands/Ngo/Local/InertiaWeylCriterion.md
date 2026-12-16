# The image on inertia coinvariants and the Weyl criterion

This is the geometric point comparison in the last step of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.9, Proposition 3.9.2, pp. 50–53. It is formulated on lattices
so that it can be applied after the geometric component groups and their
maps have been computed.

Let $D,E$ be finite reduced based root data. The motivating example is the
embedding of $G$ in the auxiliary $G_1$ with torus centre. The index sets
of the roots correspond by $e$ and the Weyl groups by $\omega$, carrying
each reflection to the corresponding reflection. Only $E$ is required to
have torsion-free quotient of its character lattice by the roots.

Write $I$ for inertia and $w:I\to W_D$ for the Weyl homomorphism in a chosen
cameral frame. The cocharacter lattices $Y_D,Y_E$ carry $I$-actions $\rho,\tau$.
`IsWeylAction` says that the action is given by the coweight equivalence
of the **inverse** of the specified Weyl element, since that equivalence
is contravariant. Assume this for $\tau$ and $\omega\circ w$. An injective
intertwiner $f:Y_D\to Y_E$ carries every coroot to the corresponding coroot.
The source action is specified through equivariance. No extra equation for
$\rho$ is needed.

`inertiaImage f` is $B=\operatorname{im}((Y_D)_I\to (Y_E)_I)$ and
`inertiaImageProjection f` is the surjection $q:Y_D\to B$ obtained by
passing to coinvariants and restricting the codomain to the image.
For any algebraically closed field $K$ and $\kappa:Y_D\to K^\times$,
`InertiaWeylCriterionStatement` says

$$
  (\exists!\,\chi:B\to K^\times,\ \chi\circ q=\kappa)
  \quad\Longleftrightarrow\quad
  w(I)\subseteq\langle s_i\mid\kappa(\alpha_i^\vee)=1\rangle .
$$

Here all characters are homomorphisms. The subgroup on the right is
`dualRootWeyl D κ`, defined using the roots of the dual datum that are
trivial at $\kappa$. As in the proof on p. 53, the subgroup on the left of
the containment is the **image of inertia**. The component group printed
in that position on p. 50 instead contributes to the character group of
the diagonalizable group. The formula concerns geometric points. The
scheme structure, the identification of the reflection subgroup with the
Weyl group of the connected centralizer, and the geometric construction of
$f$ are separate from this comparison.
