# Local torus lifts and the generic action

To use the common integral adjoint quotient in Waldspurger §5.4 one
needs the action on the generic group even when the adjoint point has
no rational lift. `modelPoint` views a point of the generic group as
a point of its integral model over the same test scheme, using the
specified generic isomorphism. This map is injective, commutes with
model homomorphisms and carries the constant family of a genericized
section to that of the section.

`CommonAdjoint.original_lift` uses these three facts to identify the
action with ordinary conjugation wherever a lift exists.
`TorusLift` gives a flat surjection onto the subgroup in the adjoint
group and a morphism into the Levi lifting its composite. In `fixes`,
take an integral section whose generic point comes from that subgroup.
Locally its action is conjugation by a point of the Levi, hence fixes
every point of the torus defining the Levi. Equality after the flat
surjective pullback proves equality of the original morphisms.
