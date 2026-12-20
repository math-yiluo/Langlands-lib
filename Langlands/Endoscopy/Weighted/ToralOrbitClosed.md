# Rational adjoint orbits of regular toral elements

The Levi integrals in Waldspurger, *À propos du lemme fondamental
pondéré tordu* (2009), §4.4, pp. 146–147, involve regular Lie algebra
elements. For the compact open unit test, the integrability criterion
in `CentralProjection.LieFactorsStatement` uses a continuous action and
a closed orbit. This module separates these two local facts.

## Continuity

For an affine group scheme locally of finite type over a
nonarchimedean local field, `RationalLie.adjoint_continuous` proves
joint continuity for the rational point topology on the group and
the module topology on `RationalLie.Space`. Choose finite coordinates
on the Lie algebra. Both coordinate changes are continuous linear
maps. In these coordinates the action is multiplication by the
rational matrix of `Lie.adjointRepresentation`. Its entries are
continuous functions on the group and matrix-vector multiplication
is continuous in both arguments. This part uses no restriction on
the characteristic.

## Closedness

`RationalLie.ToralOrbitClosedStatement` asks for a connected reductive
group in the same setting over a field of characteristic zero. Let
$x$ have nonzero Lie discriminant and suppose that its full scheme
centralizer is represented by a maximal torus. Then the orbit
$\{\operatorname{Ad}(g)x \mid g\in G(F)\}$ is closed in the module
topology. This is a statement about one rational orbit, even if its
geometric orbit contains several rational orbits.

Closedness is stated here without proof. The torus hypothesis is
explicit because the discriminant used here takes the determinant on
the quotient by the kernel of $\operatorname{ad}(x)$, whose dimension
can vary with $x$.
