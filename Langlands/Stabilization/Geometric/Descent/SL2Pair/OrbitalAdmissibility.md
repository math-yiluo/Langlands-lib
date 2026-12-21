# Admissibility and noncentrality of the quarter turn and shear

Use the semisimple support and orbital basis of Arthur, *A stable trace
formula I*, §1, pp. 15–19. In the split product over $\mathbb Q$ with
trivial central data, `gammaIndex` is the index of the orbit of the quarter
turn in the first factor and the upper shear in the second. It is defined
for every finite $S$ containing the infinite places. The construction uses
`Hilbert90Statement`, `RestrictedProductStatement` and `JordanStatement`
and takes the geometric tests and distribution basis as parameters.

Assuming `DiscriminantStatement`, `gammaIndex_admissible_iff` says this
index is admissible exactly when $S$ also contains every place over $2$.
The rational orbit criterion reduces the calculation to the localized
polynomial for the quarter turn paired with the identity. The first
singleton criterion in `DiscriminantStatement` then gives this assertion.

`gammaOrbit_noncentral` works over any number field. If one member of the
semisimple orbit is central at a place in $S$, cancelling the central
translation and undoing conjugation show that the localized representative
is central there. Under the localization comparison the representative is
the same quarter turn over the completion, contrary to `JordanStatement`
applied to that field. For the index over $\mathbb Q$, identifying the
semisimple class in the supplied basis thus gives noncentrality at every
place in $S$. In the identity class each representative is in the range
of the central embedding, so the infinite place rules out membership
in `Γunip` even before imposing the dyadic condition.
