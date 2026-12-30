# Smooth equations for finite transporters on an integral model

Let $O$ be a domain with fraction field $K$, and let $M$ be an affine
integral group model over $O$. For a predicate $P$ on its integral
sections, `FiniteTransporter.SmoothCondition M P` asks for an ideal $I$
in the coordinate algebra $D$ of $M$ such that $D/I$ is smooth over $O$
and a section satisfies $P$ precisely when its evaluation map kills $I$.
The predicate describes the locus on $O$-points. It is useful for imposing
extra equations before choosing local coordinates on a residue fibre.

The two results below assume $M$ smooth. They extract the smooth locus
used in the [finite transporter lifting argument](FacetMotionFiniteLift.md)
without requiring the base to be Henselian.

## Two homomorphisms

For a finite group $W$ of order invertible in $O$ and two homomorphisms
$a,b:W\to M(O)$, `smooth_group` proves `SmoothCondition` for the equations

$$
x a(w) = b(w)x \qquad (w\in W).
$$

On affine points, $w$ acts by $x\mapsto b(w)x a(w)^{-1}$, with the
sections extended to the test algebra. The pullbacks of this action
compose in the opposite order. Smoothness of $M$ gives smoothness of $D$
by the [coordinate algebra comparison](../../GroupScheme/Torus/FixedSubgroupSmoothAlgebraBridge.md).
The [smooth fixed ideal theorem](../../GroupScheme/FixedWeilProof.md)
then gives an ideal $I$ with smooth quotient whose vanishing is equivalent
to invariance of the evaluation map under every pullback. Specializing
to $O$ and using the naturality of point coordinates identifies these
equalities with the displayed equations.

## Commuting pairs

Suppose finitely many pairs $(a_i,b_i)$ commute pairwise in
$M(O)\times M(O)$ and each has $n$-th power one for a common $n$ invertible
in $O$. In `smooth_commuting`, take $W$ to be the product of their cyclic
subgroups. Each cyclic factor has order dividing $n$, so the product has
order dividing $n^{\#\{i\}}$. The image of this order is a unit in $O$,
which also gives finiteness of $W$ via its nonzero natural cardinality.

Commutation gives a homomorphism $\phi$ from the product into the group
of pairs, with image the join of the cyclic subgroups. For a fixed $x$,
the pairs $(p,q)$ satisfying $x p x^{-1}=q$ form the equalizer subgroup
of the conjugated first projection and the second projection. It contains
the image of $\phi$ exactly when it contains each generator. Thus
`smooth_group` for the two projections of $\phi$ supplies the smooth
condition for the original list.
