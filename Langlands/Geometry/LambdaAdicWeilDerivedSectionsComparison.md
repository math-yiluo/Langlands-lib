# Deriving a pullback identity for sections

Let direct image followed by an exact functor of sections be naturally
isomorphic to a functor of sections on the source.
`rightDerivedSectionsOverExact` derives this identification, with the exact
functor at the base applied to complexes degreewise.

In `rightDerivedSectionsOverExact_pullback`, an underived restriction
transformation and an isomorphism between two exact functors determine the
effect of the derived restriction. To check the identity, the proof uses the
universal property of the right derived functor for the quasi-isomorphisms of
the homotopy category. Precomposition with its unit reduces the identity to
one on cochain complexes. Naturality of the units and the degreewise
factorization isomorphisms reduce this to the given equation in each degree.

This is a categorical consequence of the right-derived functor and pullback
constructions of `weil-conjectures`. It is used to carry a sections restriction
identity to the operator comparison in Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
