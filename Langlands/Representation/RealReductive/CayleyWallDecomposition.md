# The single-wall case inside a connected zero Levi

Let $S$ be the inducing parabolic pair, $P$ an outer pair with smaller or
equal split part, and $Q$ the corresponding inner pair in the zero Levi of
$P$. The predicate `HasOnePairWallSeries` specifies the data used in
`CayleyOnePairRealization`. A real root of a theta-stable Cartan with split
part that of $Q$ admits an inverse Cayley transform to a compact Cartan.
The Harish-Chandra parameter there is singular precisely on the transformed
root pair. The given coefficient satisfies `IsWallLeviSeries` for the
strictly positive parameter roots and the chosen transformed root. This
includes the extension by the prescribed sign and the finite-index induction.
The measurable structure is Borel and the slice measure is Haar.

`hasCayleyDecomposition_of_onePairWall` applies to an irreducible unitary
discrete series of the zero Levi of $S$ with imaginary exponent. Assume
full real points for the ambient group and the zero Levi of $P$, and
topological connectedness of the latter. The regular element of $P$ must
lie in the closed positive chamber of $S$, the inner exponent must vanish,
and the coefficient on $Q$ must satisfy `HasOnePairWallSeries`. Finally
assume the ambient commutant dimension is at most two.

The zero Levi of $Q$ is identified with the original zero Levi by
`zeroLeviParabolicCoefficientEquiv`. This preserves the matrix realization
and the involution, so `isIrreducibleDiscreteSeries_toUnitsEquiv` transports
the discrete series. Compact Cartans give cuspidality of both pairs via
the Lie algebra identification `zeroLeviLieAlgebraEquiv`. For $Q$ take the
zero Levi Cartan of the original theta-stable Cartan. For $P$ take the
inverse Cayley transform.

`HasOnePairWallSeries.exists_fine_limits` applies the one-pair Hilbert sum
theorem to produce two unitary limits. They are irreducible by
nondegeneracy. Since neither singular root is compact, the parameter is
regular on all compact roots and `ConnectedCompactCartanReflection` gives
fineness. `CayleyDecompositionLift` now lifts this two-term sum to the
ambient group and uses the numerical bound to prove irreducibility of the
lifts. This gives the conclusion of
`DiscreteSeriesInductionCayleyDecompositionStatement` for the indicated
data, including the singular coroot condition for the limits.
