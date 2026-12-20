# A cocharacter lift for the ambient adjoint torus

For a standard Levi, the inclusion of simple roots embeds its root lattice
as a direct summand of the ambient root lattice. This gives the lattice
calculation behind the lift from the adjoint torus of the Levi to the torus
in the ambient adjoint group. The construction uses the integral basis
`RootPairing.Base.toWeightBasisInt`, so it also works for a Levi with
empty root system.

Let $D$ be the based datum used for the Lie factor and $G$ the ambient
based datum. Write $Q_D$ and $Q_G$ for their root lattices. In compatible
coordinates the simple roots of $D$ index a subset of the simple roots of
$G$, by an embedding $e$. `lieLeviRoots` sends each simple root to the
corresponding ambient one. `lieLeviProjection` is its retraction defined
by zero on the complementary basis elements. `lieLeviProjection_roots`
checks the composite on a basis.

An enlarged cocharacter $b$ is an integral functional on $Q_D\times X_D$.
Its restriction `lieAdjointCochar` to $Q_D\times\{0\}$ is a cocharacter of
the adjoint torus of the Levi. `lieLeviLift` extends this functional to
$Q_G$ by the retraction, giving a cocharacter of the ambient adjoint torus.
`lieLeviLift_apply` and `lieLeviLift_simple` prove the restriction identities
on the whole root lattice and on its simple roots respectively.

## Compatibility of the evaluated lift

`LieAmbientPinning.ofStandardLevi` constructs `LieAmbientPinning` from
geometric maps and simple root coordinates. The hypotheses `ambient` and
`levi` express both projected evaluations in the same torus coordinates.
The first uses the ambient simple roots indexed by $e$, the second the
enlarged roots $(\alpha,0)$. The images coincide by `lieLeviLift_simple`.
The hypothesis `fixed` implies trivial inertia on the ambient cocharacter
lattice by equality on a basis.

For an element $g$ of the splitting group, lift $g$ to the separable closure.
Apply the lift to the equality of projected evaluations at $g^{-1}z$.
Stability of equality in the adjoint group and equivariance of the two
evaluations give the equality at $z$ for the two translated cocharacters.
This proves `LieAmbientPinning.lifts` without imposing equivariance on the
chosen lattice retraction. The corrected inertia sum in `LieCompactCharacter`
can therefore be formed on the ambient lattice. The construction supplies
the lift used in that sum. It does not assert surjectivity on all integral
points, and it requires the indicated geometric maps and their coordinate
formulas.
