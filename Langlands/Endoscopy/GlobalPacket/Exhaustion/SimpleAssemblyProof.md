# Returning the packet comparison to the original spectrum

`simpleAssembly` proves `SimpleAssemblyStatement`. The theorem
`HeckeDiagram.Twisted.ComparisonData.from_formula` gives `U.Conclusion`
from the stabilization, descent and realization assumptions together with
induction and separation. Its spectral identity allows `at_parameters` to
produce one expansion for the chosen comparison and parameter data.

Fix the simple sites, spectra and lower degree, frame and local model
hypotheses. Apply `SimpleInputsStatement` to this expansion. Keep the
decomposition on the original display and the equality of the closed
fibres. Take any principal matching. The same result supplies ordinary
assembly inputs on the enlarged display and identifies the comparison rows
at nonnegative radii. In particular it identifies them at every parameter
radius by `HeckeParameter.t_nonneg`.

The lemma `onSite` substitutes these row equalities into the transfer
hypotheses and applies `LocalAssemblyStatement`. It keeps the constructed
actions and rewrites the matching conclusion with the prescribed rows.
The lemma `original` transports the assembly conclusion using the equality
of selected isotypic sets given by the ordinary model's `parts_eq`.

* For each parameter and test, regard the conjunction of the two trace
  series as a predicate of the selected set. This changes the domain of
  the automorphic sum and the space of the compressed operator together.
* Take the closed sum of the same sets and its inverse image in the
  discrete part. This gives the required ranges for the inverse isometry
  on the original display.

The integrated action on the whole discrete part is unchanged. The same
isometry and its intertwining equations therefore suffice.
