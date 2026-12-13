# Addition and pullback of rational polarizations

For an abelian scheme $A$ with a chosen dual presentation $W$ and the Picard comparison hypotheses `Prerequisites`, `DualWitness.IsRationalPolarization` means that a positive integer multiple of a rational map $A\to A^\vee$ is the image of an actual polarization. This is the condition used in `KottwitzPointCount.VirtualDatum.isPolarization` in `Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum`.

`RationalPolarizationLawsStatement` specializes to an algebraically closed ground field of arbitrary characteristic. It asserts closure under addition of two such maps and under pullback by an automorphism in the rationalized category. The latter operation takes $f$ to $e^\vee f e$ using the same presentation of the dual.

These laws isolate the geometric step in changing a rational polarization by a sum of adjoint squares. The addition law comes from tensoring ample line bundles and adding their Mumford maps, after clearing denominators. For pullback, clearing denominators in a rational automorphism gives an isogeny, and the denominator enters the pullback twice. These are consequences of the geometric polarization criterion `isPolarization_of_nsmul_mumford` and the integral pullback law `isPolarization_integralDualPullbackHom`.
