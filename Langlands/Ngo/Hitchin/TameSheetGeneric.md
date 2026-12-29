# The generic point of a branch over a coordinate disc

The extension and central representative tests in `MarkedTameSheetsStatement`
use a field $F$ over $K=k((t))$ and the disc ring $O=k[[t]]$. The two
lemmas in `NeutralKernel.Support.Disc` identify the maps used by these tests.
They need only the scalar tower $O\to K\to F$ for the field extension.

In `field_to_disc`, the underlying map of the given lift to the overlap is
$\operatorname{Spec}F\to\operatorname{Spec}K$. The coefficient map in
`puncturedSpec` acts as the identity on power series over $k$. The overlap
therefore maps to the disc by the inclusion $O\to K$. The scalar tower
identity identifies the composite with the structural map induced by
$O\to F$.

For `range_field` the curve is smooth of relative dimension one and
geometrically connected. The map $O\to F$ is injective since it factors
through the fraction field $K$. The point of $\operatorname{Spec}F$
therefore contracts to the zero ideal of $O$, which specializes to every
point of the disc.

Pull back a nonempty open of the curve along the isomorphism given by
base change by the identity of $k$. `FormalDisc.extend_preimage_ne_bot`
shows that the extended disc meets this open. Projecting the extended disc
back to the curve recovers the original disc, since the coefficient map
is the identity. Openness then puts the image of the generic point in the
original open. In particular the result applies to the regular locus as
soon as it contains the mark.
