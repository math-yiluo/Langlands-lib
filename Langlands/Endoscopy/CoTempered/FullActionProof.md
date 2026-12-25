# Proof of the identifications on the summands

`fullAction` proves `FullActionStatement`: a full-group action whose
value on each whole induction is the prescribed induction (`FullAction.Induces`)
yields `InductionImages` for every choice of counts and splitting.

## Transport along the group equality

Identify the two point groups by injectivity of the catalog index. After
eliminating this equality, `along` is the given action followed by the
inclusion into smooth representations. Hence it is additive
(`alongAdditive`) and sends every irreducible model to the specified dual
model (`alongModel`). The label is transported along the same equality of
groups as in `Swap.old`.

## Images of the summands

For a residual occurrence `d`, take the smoothness, finite length and
comparison isomorphism for the whole induction from `Induces`. Each
summand inclusion has the corresponding projection as a left inverse, so it
is injective and identifies its model with its range
(`rangeEquivOfInjective`). The range is smooth as a subrepresentation and
has finite length by this isomorphism. Apply the functor to the inverse
isomorphism in the finite-length subcategory and compose with the model
comparison. This is the lemma `imageOfRange`.

For the summand indexed by `b`, `N.preserves` identifies its original
label with the packet label at `N.matchOcc ⟨d,b⟩`. Thus the target of
the composite is precisely the model with the dual label at that
occurrence. With the finite-length subcategory as the object property, the
functor `along`, the whole-induction isomorphism and these summand
isomorphisms supply `DualImages` for each `d`, as required by
`InductionImages`.
