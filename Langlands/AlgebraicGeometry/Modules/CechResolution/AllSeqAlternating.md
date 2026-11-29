# Restriction from all Čech tuples to increasing tuples

Fix a finite ordered affine cover and a module sheaf on a scheme. Project the
sheafified Čech complex onto the components indexed by strictly increasing tuples.
Faces of an increasing tuple remain increasing, so the projection commutes with
the alternating restriction differential. It also preserves the augmentation
from the module sheaf. On global sections the induced cochain map extracts the
original cochain value at each increasing tuple.

For a quasi-coherent module on a scheme separated over an affine base,
`cohomologyIso_restrictIncreasing` identifies the two comparisons to actual
derived cohomology. The restriction map lies over the identity on the original
module sheaf. Naturality of the acyclic-resolution comparison therefore gives
the equality in every degree. The proof uses the section identifications in
`AllSeqCohomology` and `CechResolution.Comparison`.
