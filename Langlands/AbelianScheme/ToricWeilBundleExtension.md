# Extending the Poincaré line bundle and its multiplication comparison

This gives the line-bundle extension needed for the finite-point comparison
in SGA 7 I, Exposé IX, 2.4 a). Take the Poincaré bundle on the abelian
self-product along the given homomorphism to the dual, with the parameter in
the first coordinate. The generic self-product is the generic fibre of the
smooth self-product over the discrete valuation ring, so its line bundle
extends by `exists_lineBundle_extension_of_smoothDvr`.

The structural morphisms of the model and its self-product are smooth,
quasi-compact, separated, and geometrically connected. Their unit sections
let `smoothDvr_generic_pullback_injective` identify line-bundle classes by
their generic restrictions. The two restrictions of the extended bundle to
the unit axes are therefore trivial. The two multiplication pullbacks agree
by the same injectivity on the self-product, using
`nonempty_poincareMultiplicationIso` on the generic fibre. The proof takes
actual isomorphisms from these equalities of classes.
