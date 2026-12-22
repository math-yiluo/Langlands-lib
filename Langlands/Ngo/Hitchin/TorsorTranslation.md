# Translation of centralizer torsors

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
the global Picard factor acts by twisting. To analyze this operation over
the complement of the marked points, one can transport translation of
torsors along the equivalence given by a regular orbit. This module develops
the translation on torsors over any scheme.

For an affine commutative group scheme $H$, `DiscProduct.tensorTorsors`
chooses a contracted product of two left fppf torsors and `tensorBy R`
forms the left translation functor. A section of $R$ gives the natural
unit comparison `tensorUnit`. In `tensorAssoc`, naturality of the
associator follows by checking both composites on triple representatives.

Assume in addition that $H$ is flat and locally of finite presentation.
`tensorEquivalence R` uses translation by the inverse torsor as an inverse.
Evaluation trivializes the product of the inverse torsor with $R$ and the
braiding gives a section in the opposite order. The two unit and associativity
comparisons then give the isomorphisms with identity functors needed to
construct an equivalence. This uses the groupoid of torsors and requires
no representing scheme for a Picard functor.
