# Regular-trace Haar normalization for similitudes

`localLieTraceHaar` is the additive measure from the regular trace
pairing on the similitude Lie algebra over a finite completion of
\(\mathbb Q\). To construct `localSimilitudeTraceHaar`, start with any
local group Haar measure. Its volume on deep congruence subgroups is a
positive constant times the volume of the corresponding Lie lattices.
Dividing by that constant gives equality of the two volumes at
sufficiently deep levels for each full order.

`realSliceTraceHaar` has density one in the exponential coordinates of
the skew Lie algebra. It is obtained by dividing a real Haar measure by
its positive density relative to the regular trace form.

`areTraceCompatible_of_localTraceProducts` assumes that finite adelic
Haar measures have the indicated cylinder products with common
convergence data. The normalized local measures satisfy the equal
deep-level volume condition with factor one. Cofinite integral
intertwiners give finite trace compatibility by
`finiteTraceCompatible_hermitianTwist`. Both real measures have trace
density one, so the two slice products satisfy `AreTraceCompatible`.
