# The affine quotient by the deck group

For a diagonal pencil of positive exponent \(n\), put
\(B=P.\mathrm{rationalPatch}(s)\), \(G=\mu_n(K)\) and \(A=B^G\).
Here \(A\) is `deckFixed`. The scoped action `deckAction` in the
`DiagonalPencil` namespace is the action on functions by `rationalDeck`.

`deckGalois` proves `IsGaloisGroup G A B` in the ring sense. The action
is faithful by `rationalDeck_free` applied to the identity homomorphism.
It commutes with multiplication by elements of \(A\), and every invariant
is in the image of \(A\) by its definition.

The projection to the parameter line factors through `fixedProject`
because the parameter is invariant. This gives an injection \(k[t]\to A\).
Since \(k[t]\) is Noetherian and \(B\) is finite over it, the submodule
\(A\) is finite over \(k[t]\). Also \(B\) is finite over \(A\) by the
same set of generators. These are `injective_fixedProject`,
`finite_fixedProject` and `finite_deck`.

`deckFixed_dedekind` derives the Dedekind property for \(A\). The
finite projection gives Noetherianity and dimension at most one.
To see integral closedness, embed the fraction field of \(A\) into
that of \(B\) and extend the group action to fractions. An element of
the smaller field integral over \(A\) maps to an element integral over
\(B\), hence to some \(b\in B\) by `DiagonalPlace`. Every group element
fixes its image, so injectivity forces \(b\in A\).
