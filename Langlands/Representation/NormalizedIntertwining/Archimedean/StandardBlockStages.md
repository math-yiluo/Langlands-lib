# Constituents of inductions of standard modules

Present each coefficient standard module as the normalized induction of its
singleton standard blocks. Induction in stages identifies the induction of
these coefficient standards with a single induction from the flattened Levi.
In the flattened induction the twist on each singleton is the twist on its
original coefficient. `StandardBlockRefinement` identifies the flattened
induction with the standard module of the twisted union.

The theorem `blockInductionStagesAtZero` inverts the coefficient
isomorphisms from the product presentations and applies `refinementEquiv`
with zero inner twists. The real and complex compact factorizations give
the required instance over each field.

The proof transports constituents in both directions along the two
isomorphisms of compact and complexified Lie actions. This gives the
constituent comparison used in `ProductParameterProof`.
