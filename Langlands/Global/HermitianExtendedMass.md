# Stabilizer covolumes from normalized Hermitian fibers

Let the coefficient algebra be finite dimensional and simple over the rationals, with an involution of the second kind, and suppose that each nonzero element is a unit. Extend a nonempty diagonal Hermitian space with invertible symmetric entries by a hyperbolic plane. The ambient group is its adelic isometry group. For each rational symmetric level $i$, take the representative with parameter `planeParameter θ i` and use the product measure on that level given by `IsNormalizedPlaneFamily`.

`HasFinitePlaneStabilizerVolume θ c z` means that some Haar measure on the adelic stabilizer at parameter $z$ gives a fundamental domain for its rational diagonal subgroup finite mass.

`IsNormalizedPlaneFamily.stabilizer_mass` assumes Haar measures on all stabilizers with finite covolume and the orbit product formula for the given ambient Haar measure and fibers. It shows that every stabilizer covolume equals the ambient covolume, including the one on the zero level. To see this, apply `kernelLimit` with constant weight the real mass of the ambient domain. Its phase identity and growth estimates supply the hypotheses of `planeStabilizerMass_eq_of_phase`. The finite component of each fiber is nonzero and supported on the indicated level by the normalized family results. The finiteness conclusion of `planeVolume_finite_of_stabilizers` lets us recover the ambient mass from its real value.

For `IsNormalizedPlaneFamily.mass_eq_mul_scale` assume the ambient Haar measure $\mu$ is also right invariant, the rational stabilizers have finite covolume at all levels and the respective orbits are conull for the fiber measures. Given any Haar measure $\kappa$ on the stabilizer at a level and any rectangle scale $s$ for this measure, the conclusion is

$$
\kappa(\mathcal D_{\rm stab}) = \mu(\mathcal D_{\rm amb})\,s.
$$

Here an orbit rectangle has ambient side $R$, stabilizer side $E$ and orbit side $W$. The scale satisfies $\kappa(E)\rho(W)=\mu(R)s$ on one measurable rectangle of finite positive ambient mass, where $\rho$ is the fiber measure.

The proof constructs the product normalization in `HasFinitePlaneStabilizerVolume.normalizedHaar`. Finite covolume gives right invariance of a stabilizer Haar measure. The fibers of `planeProjection` are left cosets, and the action preserves the orbit measure. Hence `exists_uniformOrbitScale` gives one scale for all rectangles. Rescaling the stabilizer measure by its inverse gives scale one and the product formula by `planeOrbitProduct`. Apply the normalized mass identity and use uniqueness of Haar measure in `HasOrbitRectangleScale.mass_eq_of_normalized` to transfer it to the given rectangle scale.
