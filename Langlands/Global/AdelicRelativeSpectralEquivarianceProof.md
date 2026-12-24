# Equivariance of the relative spectral transform

`Langlands.Global.relativeSpectralEquivariance` proves
[`RelativeSpectralEquivarianceStatement`](AdelicRelativeSpectralEquivariance.md).
The statement page gives the comparison with Arthur, §7, and Mœglin and
Waldspurger, VI.2.1. The proof here derives the representation comparison
for the Library's split-centre quotient and relative normalization.

`exists_transform` specializes `relativeSpectralTransform` to the bundled
data, retaining its packet formula, density and range. Apply
[`imaginaryInducedAction`](AdelicImaginaryInducedActionProof.md) to each
inducing space for existence of the fibre actions. For **any** such
actions and any isometry satisfying `IsTransform`, `family_action`
constructs the [action on symmetric families](AdelicRelativeSpectralAction.md).

For positive matrix representation rank, `translate_packet` considers
the continuous function
$$
 y\longmapsto\bar E(A(y)\Phi)-R(y)(\bar E\Phi)
$$
for a smooth family $\Phi$. The [fibre averaging formula](AdelicRelativeSpectralAverage.md)
and [packet convolution comparison](AdelicRelativeSpectralPacket.md)
give zero integral against each left-finite test, since $\bar E$ passes
through the Bochner integral. `zero_of_averages` makes the difference
zero at every $y$. This argument requires no preservation of $K$-finiteness
by individual translates and applies also to residual inducing data.

For fixed $y$, `translate_all` extends the equality of continuous linear
maps from the generating families by density of their span. In rank zero
the closed matrix realization makes the adelic group a subsingleton, so
the equality follows directly from the identity laws. Finally
[`integral_smul_isometric_orbit`](AdelicRelativeSpectralBochner.md)
uses the constant orbit norm to obtain integrability on both sides and
transports the strong Haar integral through $\bar E$ for every integrable
scalar weight.
