# Comparison rows from individual local factors

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
uses irreducibles unramified outside $S$ and their local factors on $S$
in the product construction preceding (3.5.9). This criterion separates
what is needed at each individual place from what has to hold for the
family of global tests.

Fix a localization $K$ of a positive expansion and compact coordinates
$C_e$ for every retained global datum $e$. Assume `SphericalSupport`.
In particular each active global action is unitary with spherical action on
the outside fixed space, and every label over a retained datum with a
nonzero such space is active. Use the following data.

* `CoordinateData` requires finite type locally for the target groups,
  continuity of the point maps and their inverses, and a single cylinder
  calibration per datum. With $b$ the product of the test pullback scales,
  the volume of the cylinder with outside unit condition, multiplied by
  $b$, must equal its local product volume. The latter must be positive.
* `LocalOccurrences` requires a nonzero outside fixed vector for each
  active label, unitary local factors and one nonzero bounded intertwiner
  per displayed place into the global action restricted to that place.
  There is no condition of joint equivariance on these intertwiners.

`HeckeLocalFactorsStatement` concludes `LocalProducts`, in particular
simultaneous occurrence by a continuous multilinear map into the outside
fixed space. For any marking of the local rows, suppose also `RowData`.
This consists of block evaluations, preservation by the source twist,
compatibility of both orbital maps with restriction, separate forward
matching at each local coordinate in the image, descent from standards
with the given marking, and the cuspidal charts. Then there exists a
`RowModels` realization whose tensor model uses exactly $C$.

The implication uses the results on individual factors, discrete tensors,
outside Haar measure, spherical tensors, pure tensors and spherical copies.
The local matching and the volume calibrations are hypotheses here.
