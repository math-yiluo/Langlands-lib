# Finite powers for the norm presentation

`PowerCoordinates.canonical J I` realizes a finite power of a commutative group
scheme over an arbitrary scheme. The index type may lie in a different universe
from the base. We take the categorical product indexed by `Shrink I` and
transport the projections and one-factor inclusions along `equivShrink`.
Commutativity follows from componentwise multiplication on scheme-valued points.
The diagonal and off-diagonal identities follow from the factor inclusion
formulas. Composing the sum of the coordinate projectors with each projection
leaves exactly one nonzero summand, proving the total identity even for an empty
index type by product extensionality.

An affine structure morphism stays affine and a smooth one stays smooth.
For a smooth group with geometrically connected fibers the product also has
geometrically connected fibers. The proof uses stability of the conjunction of
smoothness and geometric connectedness under base change and composition,
together with the identity case. The construction `iso` compares two choices
of power coordinates by assembling their single-factor maps. The resulting
isomorphism over the base gives a pullback square and transfers these three
properties to arbitrary power coordinates.

This is auxiliary product geometry for the norm and relation groups in the
component computation of Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
used in *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3.
The product argument follows from the universal property of finite products
and the additive calculus of commutative group schemes.
