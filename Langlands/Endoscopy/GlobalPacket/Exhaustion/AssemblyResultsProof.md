# Proof of the comparison from stabilization and packet transfer

The proof specializes `simpleAssembly`. Its two groups of auxiliary results
are supplied by explicit proofs at the universes of the chosen packets,
component groups, copies, local Hilbert spaces and orbit data.

* `comparisonTools` constructs `AssemblyTheorems`. It supplies slice
  transfer and matching, product traces and the passage to joint levels,
  the ordinary and split trace identities, and the projection, equivalence,
  multiplicity and exhaustion theorems used in assembling the closed fibres.
* `localTools` extends these results to `LocalAssemblyTheorems`. It supplies
  `sliceAssembly`, the construction from local admissible models, the
  restricted Hilbert product and action results, and the slice family,
  level and measure results used to pass from separated functions to the
  specified tests.

Given stabilization and triplet descent, apply `simpleAssembly` with
`simpleInputs`, `localAssembly`, `localTools`, `principalMatching` and
`principalSystem`. The constituent and realization hypotheses, the formula
and the site data are left as arguments in the resulting implication. In
particular no extra equality between the two displays is used.
