# Centralizer measures of mass one on a fixed neighborhood

The global Levi evaluations in Arthur, *A stable trace formula III. Proof
of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), require compatible
local orbital coordinates. This is an auxiliary choice of scale for the
centralizer volumes in `HaarFamily`. Its purpose is to keep that choice
fixed under the full rational centre. Agreement with a prescribed stable
basis requires a further comparison.

In a locally compact second countable Hausdorff group $H$, `UnitMass U x σ`
means that $σ$ is the image on $H$ of a bi-invariant Haar measure on
$H_x$ and gives $U$ mass one. Haar uniqueness on the closed subgroup makes
such an image unique. Indeed the two measures differ by a scalar, which
must equal one on evaluating their images on $U$.

For a commutative centralizer, suppose $U$ is a measurable neighborhood
of the identity and $H_x\cap U$ is contained in a compact set. Its inverse
image in $H_x$ has positive mass by the neighborhood condition and finite
mass by closedness of the embedding. Rescaling by the inverse of this mass
proves `exists_unitMass`.

`unitImage U` selects this image where it exists and assigns zero elsewhere.
It is sigma-finite at each argument. Multiplying $x$ by any central element
preserves its centralizer and hence the selection criterion. If $U$ is
measurable and invariant under conjugation, conjugating a Haar image
preserves the mass condition. The inverse conjugation gives the converse,
so the zero extension is also covariant. No freeness of central translation
on conjugacy classes is used.

`conjugateInterior K` is the union of all conjugates of the interior of
$K$. It is open and conjugation invariant, and contains a neighborhood
of one whenever $K$ does. The compact bound is required only on its
intersection with the centralizer.
