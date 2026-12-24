# Inertia and regular reduction in the Levi

`ToralPoint.integerValues` views an integral toral vector as a map from
the character lattice into the integers of the separable closure.
`ToralPoint.residuePoint` composes this map with reduction to the residue
field. A root with valuation zero has nonzero evaluation there.

Suppose the field has prime characteristic \(p\) prime to the ambient
Weyl group order. Let \(M\) be a reflection-stable subset of roots. For a
rational regular parameter for \(M\) with unramified diagram action, let
\(Z\) be an integral representative on which the roots in \(M\) all take
unit values. `RegularParameter.unramified_of_unit_roots` proves that every
\(Z(x)\) lies in the inertia fixed field, including for characters outside
the span of the Levi roots.

Indeed, the characteristic of the residue field is also \(p\), and the
subsystem Weyl group order divides the ambient order. The reduced vector
is regular for the subsystem on the same lattice. Thus `toralRegular_free`
gives trivial stabilizer in the Levi Weyl group. For each inertia element,
rationality of the orbit and triviality of the diagram action on inertia
give a Weyl element relating the vector and its conjugate. Inertia acts
trivially on the residue field, so the inverse Weyl element fixes the
reduced vector. It is the identity, which gives the assertion.

This is the toral argument for the unramified regular Levi situation of
Halleck-Dubé, Lemma 16.22, pp. 160–161, around (16.4.4). It isolates the
consequence of unit Levi root values needed for integral valuation steps
in the complement.
