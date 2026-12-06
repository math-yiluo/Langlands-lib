# The de Rham comparison at each small Harris CM level

The theorem `cmHarrisBettiSmoothLevel` proves
`CMHarrisBettiSmoothLevelStatement D C ρ`. For division data, it gives the
isomorphism from complexified Betti cohomology to relative Lie algebra
cohomology on the small-level presheaves, for each scalar embedding and
degree.

At a small level `U`, the component is the composite of
`cmHarrisFullComplexBettiDeRhamEquiv` with the inverse of
`cmHarrisFullCochainCohomologyEquiv`. The first identifies complexified
Betti cohomology with the cohomology of equivariant global forms on the
translated ball cover. The second identifies the cohomology of those
forms with relative cohomology for the actual Harris stabilizer and
the tensor of fixed-level smooth functions with the complex coefficient
representation. Its inverse construction evaluates a form at the origin
in each real frame and undoes the coefficient action.

For a transporter `b : V ⟶ U`, its element in the ordinary level category
acts on the cover by right translation of the finite adelic coordinate.
The map on the complexified Betti presheaf is scalar extension of the
Betti pullback. The map on the relative presheaf is induced by translation
of the fixed-level functions tensored with the identity on the coefficient
representation. The two comparison maps send these maps to the same
pullback on the cohomology of global forms. Applying the relative-to-form
equivalence at `V` gives the naturality equality by injectivity.

The double quotient and its level maps follow Harris–Taylor, *The Geometry
and Cohomology of Some Simple Shimura Varieties*, Chapter III, §1, p. 92.
The comparison through global forms uses the de Rham and relative
cohomology constructions of Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition, Chapter VII, §§2.2, 2.5 and 2.7, pp. 139–142.
