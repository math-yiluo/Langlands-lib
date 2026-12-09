# Spherical averaging of the boundary cocycle

`harrisBallBoundaryProbability r` normalizes the polar measure on the sphere of isotropic directions in signature \((r+1,1)\). This measure has positive finite mass by the polar construction. For \(s\in\mathbb R\), `harrisBallSphericalWeight s g` averages \(\lvert j(g,z)\rvert^{-s}\) against that probability measure, where \(j\) is the last-coordinate cocycle from `HarrisBallBoundaryAction`. The denominator is continuous and nonzero on the compact sphere. Consequently the weight is finite and positive, and the compact-domain parametric integral gives continuity when the place set is finite.

The cocycle identity and the modulus-one compact denominator give left compact invariance. Right compact invariance also uses preservation of the polar measure by the compact action. For the product formula, right invariance of the compact probability measure and transitivity show that the compact orbit integral of a measurable nonnegative function is independent of the starting direction. Tonelli and preservation of the sphere probability identify this constant with the sphere integral. Applying the cocycle identity to \(xky\) and this averaging identity to the direction \(y\cdot z\) gives
\[
\int_K w_s(xky)\,dk = w_s(x)w_s(y).
\]
