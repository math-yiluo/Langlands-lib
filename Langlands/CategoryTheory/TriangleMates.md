# Taking mates and evaluating triangle vertices

The adjunction on triangle categories has componentwise unit and counit. Consequently the inverse
mate of a square of triangle functors, evaluated at any vertex, is the inverse mate of the square
of functors at that vertex. `triangleMate_hom₁`, `triangleMate_hom₂` and `triangleMate_hom₃` give the
three formulas by evaluating the unit and counit in the expression for `mateEquiv.symm`.

`inverseMate_app_of_identifications` allows natural isomorphisms identifying the source and target
vertex functors. It expresses the conjugated square on right adjoints as the inverse of the
conjugated forward isomorphism, then uses compatibility of mates with whiskering.
`mateEquiv_paste_inv_three` applies the compatibility of mates with pasting twice and expresses the
pasted inverse as the inverse of the pasted isomorphism. These are formal consequences of the
mates correspondence in Mathlib and the whiskering lemmas in `WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates`.
