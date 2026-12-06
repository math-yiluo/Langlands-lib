# Enveloping centers of finite products

An enveloping operator from one coordinate commutes with the
Lie directions in all other coordinates. This gives the inclusion
of the corresponding center in the full enveloping center.

For finitely many copies of any Lie algebra over a field,
`coordinateCenterAlgebra_eq_top` shows that those images generate the full
enveloping center. In a product indexed by `Fin p`, split off the first
coordinate. The center of the product is the tensor product of the
two centers by `envelopingProductCenter`. Under this isomorphism
the first center has image \(z \otimes 1\), and the other coordinate
centers map into the image of \(1 \otimes z'\). Induction on the
number of coordinates includes every \(1 \otimes z'\) in the generated
subalgebra. Products of such elements include every pure tensor,
and tensor-product induction includes their sums. Reindexing by a
finite enumeration preserves each coordinate inclusion.

The quotient finiteness criterion splits off one coordinate at a
time. Over the coefficient field, the center of the universal enveloping
algebra of the product Lie algebra is isomorphic to the tensor product of
the two enveloping centers. The tensor product of the factor quotients
surjects onto the full quotient. The empty product has zero Lie algebra
and its enveloping algebra is the coefficient field.

These constructions provide the passage from individual complex
places to the full archimedean center in Harish-Chandra's constant-term
argument (1968, Chapter I, §6, printed pp. 19–20, PDF pp. 29–30).
