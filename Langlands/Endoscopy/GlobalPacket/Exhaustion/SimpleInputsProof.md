# Extracting the comparison on the enlarged display

`simpleInputs` proves `SimpleInputsStatement`. Apply
`HeckeDiagram.Twisted.SpectralExpansion.conclusion` with the frames, local
models, lower ranks and realization hypotheses. This gives the decomposition
and exhaustion for the original simple stage. The model's `parts_eq`
identifies the two selections of isotypic parts at every radius and class.
Taking the closed span and its inverse image in the discrete spectrum
gives the equality of `inside` subspaces. The same identity transfers the
empty selections outside the parameter image.

Use the spherical input and the level expansion at zero for existence of
a principal matching. Fix any such matching. On a nonnegative radius take
the proper system from the simple spectra, adjoining the stable row of
the simple stage. Use zero rows elsewhere. The principal system statement
gives admissibility, and stability of the simple row reduces the class
identity to the difference of invariant and stable contributions. This
is `SimpleSites.proper_comparison` grouped by the stage transfer.

Rigidity supplies injectivity. The new levels use common norms, so the
frame at infinity carries over unchanged. Sphericity gives the outside
characters and the model contains all occurring pairs. The height and
ordinary properties come from the model at the origin. The proper system
supplies both expansions and the model's radius theorem identifies the
invariant form using its dictionary at the site.
