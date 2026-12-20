# Standard Levi faces and the adjoint map

`DiagramAdjointMap` specifies a central isogeny from a semisimple group to an adjoint group, its restriction to the pinned tori and a bijection on simple roots compatible with pullback. The construction concerns a `DiagramStandardFace` upstairs, so it also applies to a covering Levi with a positive-dimensional centre.

The defining cocharacter pushes forward by postcomposition with the torus map. The lattice pairing shows that the values of corresponding simple roots are unchanged. Thus the zero simple roots downstairs are exactly the image of the simple system of the Levi, and dominance is preserved. The cocharacter upstairs is defined over the ground field. Its image is Galois fixed by naturality. When the adjoint chamber is rational, Galois permutes the simple roots and preserves their values on this cocharacter. This proves the stability used in `cover`.

The group inclusion in `cover` is the actual Levi embedding, closed by representability of the dynamic centralizer. Its torus map is `DiagramStandardFace.torusHom` followed by the adjoint torus map. Compatibility with the ambient map and restriction of simple roots follow from the composition and pullback identities for `torusHom`.

For `preimage`, base change the representing inclusion and identify the cocharacter by the given lift. The dynamic centralizer is the torus centralizer for the map from the multiplicative group. Reflection of torus centralizers under central isogenies identifies its subgroup functor with the preimage of the centralizer downstairs. This proves the full preimage equality over the geometric field. Together with dominance it constructs `face`, the input for comparing the two adjoint actions on Lie algebras.
