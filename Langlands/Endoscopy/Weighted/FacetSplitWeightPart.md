# Weight projections through a splitting field

Let \(G\) be affine and locally of finite type over \(F\), let \(j:l\to K\)
be an embedding of fields over \(F\), and fix a cocharacter \(\psi\)
over \(F\). Write \(j_*\) for `lieAlongEmbedding` from
`FacetTameSplitFullLattice`. Choose arbitrary finite Lie coordinate systems
over \(F\) and \(l\). For each integer \(m\),
`lieAlongEmbedding_weightPart` gives

\[
 j_* \pi_m^{\psi_l} Y = \pi_m^{\psi} j_*Y.
\]

The projection on the left uses the coordinate system over \(l\) for
the base-changed group, while the one on the right uses the coordinate
system over \(F\) evaluated on \(K\).

The proof uses `Lie.kernelBaseChangeLinearEquiv` to express the vector
over \(l\) in the original Lie functor. The extensions of rational vectors
span this space over \(l\) by `Lie.mem_span_range_lieKernelMapLinear`.
Both composites are semilinear for \(j\), so it suffices to check their
values on rational vectors. These in turn are sums of weight vectors by
`Lie.iSup_weightSpace_powerHom_eq_top`. If the rational weight is \(a\),
`InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace` puts
the extended vector in weight \(a\) for \(\psi_l\). Both projectors keep
this vector if \(m=a\) and kill it otherwise, by
`Lie.FiniteCoordinates.weightPart_lieKernelMapLinear`. The two extensions
agree since \(j\) is an \(F\)-map.

For a cocharacter in the chart apartment, `Chart.InApartment.expand_weightPart`
in `FacetKPApartmentWeights` computes the split coordinates of the projection
on rational vectors. `Chart.InApartment.expand_geometric_weightPart` extends
the computation to the separable closure. On rational generators use
`weightPart_lieKernelMapLinear_base` and the rational formula. The result
extends to their span because the coordinate operation `splitWeightPart`
respects addition and scalar multiplication.

`Chart.InApartment.splitBound_weightPart_alongEmbedding` now combines the
two identities. Each toral or root coordinate is unchanged or becomes
zero, so each valuation bound persists. This proves stability of the
pulled-back split bound on \(Y\) under every weight projector over \(l\),
at every rational position and depth.
