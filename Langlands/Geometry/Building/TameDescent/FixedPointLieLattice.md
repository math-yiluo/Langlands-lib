# Lie lattice reflection for fixed-point models

`fixedPointLieLattice` proves `FixedPointLieLatticeStatement` over the
maximal unramified integers, under `HasFixedPointModel` and generic
fixed-point representability. For any smooth models of the specified
lower and upper subgroups, the preimage of the upper Lie lattice under
the generic differential is the lower Lie lattice.

## Proof

`IsFixedPointRepresentation.mem_range_targetMap_iff` evaluates the
fixed-point universal property on the dual-number test scheme.
A fixed tangent point factors as a dual-number point through the
monomorphism representing the fixed points. Its reduction is the
identity by cancellation, so it factors as a tangent point.

Suppose the image of a generic lower tangent vector belongs to the
upper lattice. Lift it to the Lie module of the upper model. Its generic
image is fixed, and the model Lie map is injective, so the lift is fixed
under the action on the upper model. The tangent fixed-point property
lifts it to the Lie module of the lower fixed-point model. The generic
differential is injective, so this is a lift of the original vector.
Conversely, the model morphism takes lower integral tangent vectors
to upper integral tangent vectors. Finally, smooth models with equal
integral points have equal Lie lattices, so the reflection holds for the
specified lower model.

## Source

The smooth fixed-point model clause is Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Propositions 12.8.5 and 12.9.4. The Lie
lattice convention is §13.3.1, and the uniqueness of the lattice for
smooth models with equal points follows from the strictly Henselian
group-scheme form of Corollary 2.10.10 and Remark 2.10.19. The
registered source is `kaletha-prasad-2023-bruhat-tits-new-approach`
with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Reflection is derived by applying the fixed-point condition to dual
numbers.
