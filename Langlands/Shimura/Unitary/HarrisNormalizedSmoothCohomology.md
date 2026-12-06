# Group cohomology from invariant forms at normalized Harris levels

The constant-form isomorphism of `SmoothFormResolution` identifies the
coefficient representation with the closed zero-forms on the convex
negative ball. The unitary factor acts trivially on constant forms.
Applying `normalizedTransportFunctor` gives `normalizedConstantFormsIso`,
which identifies the degree-zero cycles of `normalizedSmoothResolution`
with the normalized sections having the original complex coefficients.

`normalizedInvariantFormsToCohomology` applies the successive connecting
maps of `GroupCohomologyInvariantResolution` and then uses the inverse
of the constant-form isomorphism on cohomology. The map is injective in
degree zero. In positive degrees its kernel is the image of the exterior
derivative on invariant smooth forms in the preceding degree.

For each finite double coset, `normalizedTransportFunctorHecke` induces
a map of the short exact sequences of the resolution. Naturality of the
connecting maps gives commutation with these maps. Naturality of the same
transformation applied to the inverse constant-form isomorphism gives
commutation with the Hecke operator on normalized section cohomology.
