# Twisted orbits of rational points

`Langlands.BaseChange.Unitary.SimilitudeRationalOrbitClosed` concerns an affine group scheme of finite type over a number field with a central scalar torus and the hypotheses of `SimilitudeTraceNormalization`. If a group scheme automorphism fixes the positive scalar image pointwise, the twisted conjugacy orbit of each rational point is closed in the adelic group. At every place the orbit of its projection is closed in the local group for the induced automorphism. The identity automorphism gives ordinary conjugation.

This is a consequence of closedness for a discrete subgroup with compact quotient (`Langlands.Shimura.HarrisClozel.isClosed_twistedOrbit_of_compactQuotient`), the norm-one decomposition, and the continuous inclusion of a single place. It supplies the closedness needed to integrate compactly supported functions over the local orbits of rational points.
