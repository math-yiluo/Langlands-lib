# Finite Galois representatives of locally trivial cocycles

`FiniteGaloisRepresentative` records a locally trivial cocycle on a finite
Galois cover of a number field and a comparison with the given cocycle on
the algebraic-closure cover. The comparison witnesses cohomology after
refining the finite cover by the algebraic closure.

For a smooth affine group scheme, `exists_finiteGaloisRepresentative`
uses the affine torsor descended from the cocycle. The torsor is smooth
and has a point over the algebraic closure, so it has a point over a
finite Galois extension. The cocycle of that point gives the finite
representative. Over the algebraic closure, the unique group element
carrying the chosen finite-field point to the original point gives the
cochain for the comparison. At each completion, the pullback of a cover
that is faithfully flat and quasi-compact remains such a cover.
Triviality on that refinement descends to the cover of the finite
representative.
