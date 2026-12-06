# Hilbert realizations for the determinant-one Harris product

`HarrisDetOneRealRepresentation` is a continuous irreducible bounded
action on a complete complex inner product space, with admissibility
for `harrisDetOneProductCompact`. Its Lie action is on the submodule
of compact-finite vectors. The derivative condition tests the
determinant-one exponential curves in the Hilbert space.

The construction `NormOneRealRepresentation.restrictDetOneProduct`
first transports the norm-one group action to the signature matrix
chart and then restricts it along the determinant-one inclusion.
The compact matrix action agrees with the original compact action.
The scalar character preserves the complex orbit spans on passage
to determinant one, so the two compact-finite submodules identify.
Through this identification the Lie action is the restriction to
the traceless product. The norm-one orbit derivative comparison
gives the derivative condition for the restricted action.
The common infinitesimal-character test on this Lie action is the
one on the traceless restriction of the original action, by
`restrictDetOneProduct_commonCharacter_iff`.

For two realizations with the same scalar power character, bounded
Hilbert equivalence after restriction is equivalent to bounded
Hilbert equivalence of the norm-one actions. The proof extends the
intertwiner across the scalar cover and transports it back through
the norm-one chart.
