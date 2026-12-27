# Counting integration coordinates by restricted root ray

For a normalized direction \(\alpha\) in the common split dual,
`WeylLift.CompactLabel.rayMultiplicity` is the sum of the real dimensions
of all restricted root spaces whose roots normalize to \(\alpha\).
This counts both a root and its double when both occur on the ray.
Negating the roots preserves the dimensions by Cartan duality.

`finrank_ratio` computes the real dimension of the exponential chart for
the ratio of two labels \(i,j\). It is the sum of these multiplicities over
the rays positive at \(i\) and negative at \(j\). The proof starts with
`reverseSpace_eq_biSup` and adds dimensions of the independent root spaces
at the target. The map from their roots \(\beta\) back to the common dual is
the **negative** of pullback along the inverse split map for \(j\).
The sign changes target positivity to source positivity. The reverse
map is negative pullback along the split map for \(j\). Conjugation and
Cartan duality preserve dimensions, so the change of indices is valid.
Grouping the resulting sum by the normalization `rootRay` gives the formula.

`RootSpectrum.RayVolumes r` compares the volume ratio of the graded blocks
with \(r^{m_\alpha}\) on each ray of multiplicity \(m_\alpha\).
`rayVolumes_of_positive` reduces the comparison to positive rays by duality.
`volumeMatch_of_rayVolumes` specializes the dimension formula to a single
crossing, giving the hypothesis for `RootSpectrum.changeCharacter`.
For an arbitrary pair, multiplying the `WallSpectrum.forward_standard`
identities gives `scalar_standard`. If \(n\) is the real chart dimension,
the scalar for the standard character equals \(r^n\) times the scalar
for the given character. This identity holds pointwise with the scalar
functions' totalized divisions. It uses the volume comparison and does
not identify particular classical parameters.
