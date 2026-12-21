# The Lie centre of the generic product

`RationalLie.CoverDifferential.central_range` identifies the image of the differential of the central torus with the full Lie centre for the generic central isogeny in characteristic zero.

A central map sends each tangent vector to a tangent vector of the scheme-theoretic centre. Its element centralizer is therefore the full group. The adjoint differential description of the tangent centralizer, together with the coordinate formula for the Lie bracket, gives vanishing of all brackets with the image.

Conversely the differential of the central isogeny is surjective by `CoverDifferential.bijective`. Evaluation at the dual numbers decomposes it as the sum of the two component differentials. If the image is central, the second summand is central too. The differential from the semisimple cover is injective, so `CoverDifferential.eq_zero` forces the second component of the original tangent vector to vanish. The first component then gives the required preimage.
