# Right translation on symmetric families

`RelativeSpectralData.family_action` constructs a norm-preserving
representation $A$ on `Families` with continuous orbits. For each $g$,
$\Phi$ and component $i$ its representative satisfies
$$
 (A(g)\Phi)_i(x)=\rho_i(e_{r,i}x)(g)\Phi_i(x)
$$
for almost every $x$ with respect to `spectralMeasure`. Here $e_{r,i}$ is
the relative chart and the $\rho_i$ are any actions satisfying
`IsImaginaryInducedAction`. This is the action used in
[relative spectral equivariance](AdelicRelativeSpectralEquivariance.md).

On each component `l2_action` applies `exists_continuous_pointwiseL2`
to the fibre isometries. The parameter for the continuity hypothesis is
obtained by composing the relative chart, the inclusion of its subspace
and the inverse full chart. The component measure is
$w_i\,d\mu_{m_i}$ with $w_i=n_i^{-1}\kappa$ and
$\mu_{m_i}$ the spectral measure.

To check invariance under $A(g)$, `family_mem` takes the source formula
and pulls back the target formula by the volume-preserving coordinate
change $\tau$. The nonzero weights permit both formulas to be used almost
everywhere for the source spectral measure. The original symmetry and
[intertwining of the continued operators](AdelicImaginaryInducedIntertwining.md)
then give the new symmetry. Finally `pi_action` restricts the component
actions to the invariant submodule of the finite Hilbert sum. The group
laws hold componentwise, the sum of squared norms is preserved, and
continuity follows in the finite product topology.
