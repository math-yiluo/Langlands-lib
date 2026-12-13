# Local weighted bounds for Fourier transforms of elliptic subgroup orbits

`SubgroupEllipticFourierBoundOffCenter` assumes the regular subgroup orbital
estimate in lower dimensional semisimple algebras. For an open finite index
subgroup $Γ$ containing the commutator subgroup and a regular elliptic source,
any locally integrable Fourier density of the subgroup orbital distribution
satisfies a local essential adjoint-weighted bound at each point outside
the central translates of nilpotents.

The proof adapts `ellipticFourierBoundOffCenter`. On a compact open neighborhood
of the chosen point, `subgroupEllipticOrbitalAveragingComparison` and the
weighted averaging theorem from `normalizedCartanOrbitalBound` identify a
positive multiple of the distribution with a locally integrable average
on the quotient by the center. The quotient weight is right $Γ$-invariant,
so changing variables in both integrals proves subgroup invariance of the
average on the entire algebra.

Use `exists_lieSemisimpleSliceNeighborhood_mem` to choose a transverse slice
containing the point itself, inside a smaller semisimple centralizer. Restrict
the test pushforward to $Γ$ times the slice. The resulting pullback factors
through subgroup Haar by `exists_subgroupInvariantSliceDistribution`. The
slice distribution extended by zero is invariant under the preimage of $Γ$
in the centralizer units. This subgroup inherits openness, finite index and
containment of the commutator subgroup. The Fourier transform remains invariant
and has support in a closed compact-set saturation by
`subgroupSliceAverageFourierSupport`.

Apply `subgroupInvariantFourierBoundFor` with the induction hypothesis to the
Fourier transform. Double Fourier inversion preserves the bound since the
adjoint weight is even. `subgroupSliceWeightedDensity` transfers the bound
at the identity and the chosen slice point to an ambient neighborhood.
Uniqueness of locally integrable densities on the initial compact open set
and division by the comparison scalar give the required estimate.
