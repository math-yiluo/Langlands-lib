# Irreducible quotients and comparison of operators

`subrepresentationOrderIso` compares two complex representations on the same
space whose sets of acting operators coincide. A submodule is invariant for either
action exactly when it is invariant for the other. The order isomorphism
uses the same underlying submodule in each direction.

`quotientIntertwining` packages the usual surjective quotient map by a
subrepresentation, with that subrepresentation as its kernel.
`isIrreducible_quotient_of_isCoatom` applies the irreducibility criterion for
the codomain of a surjective intertwiner with maximal proper kernel.
`exists_isCoatom_of_finiteIndex` transports a maximal proper subrepresentation
of a finite-index normal restriction along `subrepresentationOrderIso`.
Existence on the restriction follows from the Library's finite-index
restriction of irreducibles.

`eq_smul_of_commute_of_isIrreducible` uses the same invariant subspace
criterion for scalar action. If an operator \(t\) commutes with an irreducible
action, the image of \(t-a\,\mathrm{id}\) is invariant. If a nonzero linear map
kills that image, irreducibility forces the image to be zero, hence \(t\)
acts by \(a\).
