# Quotient equivariance under scalar descent

`MoyPrasadHom.Commutes.of_lifted_square` descends a commutative
square of Moy–Prasad homomorphisms through compatible point and
tangent extensions. It assumes the source representatives extend
into the upstairs numerator groups and Lie lattices, and that
membership in the target denominator Lie lattice is reflected.

The proof takes two Lie representatives of the extended target
class, one obtained by applying the upstairs square and one obtained
by lifting the value of the downstairs comparison. They differ by
an element of the upstairs denominator. Reflection then gives the
same equality of quotient classes downstairs.

`Subgroup.map_eq_of_lifted_square` and its additive form descend
the two subgroup transports. The upper equality gives one inclusion
directly. For the other, choose a preimage under the downstairs map,
use injectivity of the upstairs map, and apply the subgroup preimage
identification to the chosen point.

`LiftedSquareDescentStatement` is the conjunction of the two descent
assertions for arbitrary groups, additive groups and homomorphisms, and
`liftedSquareDescent` proves it from the two lemmas.

The lemmas are the formal descent of equalities needed to use
the comparison of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 13.5.1, after scalar extension.
The registered source is `kaletha-prasad-2023-bruhat-tits-new-approach`
with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
