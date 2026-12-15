# Growth at fixed level for the covering spectrum

`KPTraceCoverData.traceLevelGrowth` is an internal sufficient condition for
`traceLevelSmoothing`. Work at the given real label in the closed sum of
genuine discrete summands. Choose a compact open subgroup at each selected
finite place and a smooth compact kernel at infinity. For vectors invariant
under the resulting joint finite level, integrate their right translates
along the infinite splitting against that kernel. The condition asks that
each such integral have a continuous representative on the automorphic
quotient with absolute value bounded by $C|g_n|$. Here $(g_n)$ is a single
sequence of continuous square-integrable real functions for the level and
kernel, while $n$ and $C$ may depend on the vector.

`traceLevelSmoothing_of_growth` assumes this condition and a nonzero
invariant measure. The measure has full support by `kpTrace_openPosMeasure`.
Include the level subspace isometrically into the full quotient $L^2$
space through the label subspace. This inclusion commutes with the Bochner
integral, so the assumed growth bounds apply to its composite with the
integrated operator. `hasCountableL2Bounds_of_growth` and
`HasCountableL2Bounds.isHilbertSchmidt` give a summable basis sum. The
inclusion preserves each term, proving the required Hilbert–Schmidt
estimate. This argument leaves the growth condition itself as a hypothesis.
