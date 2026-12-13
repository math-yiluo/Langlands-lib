# The evaluation kernel of a Cartan wave average

The evaluation functional at the identity after a smooth time average
is continuous on Haar \(L^2\). The graph norm estimate and Hahn–Banach
represent point evaluation on tests as a bounded functional of
\((1-Q)^m f\) for a fixed \(m\). Applying that power to the time average
replaces the profile by a smooth differentiated profile. The Riesz
vector of the resulting functional is the adjoint wave average of the
Riesz vector of the extended graph functional. The smooth representative
theorem gives a smooth representative of this vector.

If the profile vanishes off \([-r,r]\), the Riesz vector belongs to the
\(L^2\) subspace supported in every Cartan tube of radius \(r+\varepsilon\)
for \(\varepsilon>0\). Indeed, for a vector orthogonal to that subspace
the wave average pairs to zero with every test supported in the tube of
radius \(\varepsilon\), by adjointness and propagation. A nonnegative
smooth cutoff supported in the smaller tube then forces the averaged
vector's smooth representative to vanish at the identity. Orthogonality
therefore gives the asserted support for the Riesz vector.

The conjugate of its smooth representative is `cartanWaveKernel`. Its
topological support is in the tube of radius \(r\), and integration
against it gives evaluation of the time average. Left translation
gives the resulting kernel formula at every point.
