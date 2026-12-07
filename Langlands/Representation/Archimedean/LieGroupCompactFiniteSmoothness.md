# Smoothness of compact-finite vectors on a Lie group

The module `Langlands.Representation.Archimedean.LieGroupCompactFiniteSmoothness` extends
`Langlands.Archimedean.isSmoothVector_of_normCompactFinite` (module `CompactFiniteSmoothness`)
from the unit group of a finite-dimensional real Banach algebra to an arbitrary
finite-dimensional Lie group. The Lie group is \(G\), modelled on a finite-dimensional normed
space \(\mathfrak g\) (`ChartedSpace 𝔤 G`, `LieGroup 𝓘(ℝ, 𝔤) ∞ G`), locally compact, Hausdorff,
with a Borel Haar measure \(\mu\). The representation is \(R\), a continuous representation of
\(G\) (`IsContinuousRepresentation R`) on a complex Banach space \(E\).

## Declarations

- `isSmoothVector_compactWeightedOrbit_lieGroup_of_finiteRange`. Take a compact space \(X\)
  with a finite Borel measure \(\nu\), a continuous map \(j:X\to G\) and a continuous weight
  \(w\). If the weighted orbit average \(T v=\int_X w(x)R(j(x))v\,d\nu(x)\)
  (`compactWeightedOrbit`) has finite-dimensional range, every vector \(Tv\) is smooth
  (`IsSmoothVector 𝓘(ℝ, 𝔤) R`).
- `isSmoothVector_of_normCompactFinite_lieGroup` (main theorem). Let \(K\le G\) be a compact
  subgroup with a left-invariant Borel probability measure \(\nu\), and let \(R\) be admissible
  for \(K\) (`IsAdmissible R K`). Then every vector \(v\) whose \(K\)-orbit spans a
  finite-dimensional space (`FiniteVectors.IsFiniteVector (normCompactRepresentation K R) v`)
  is smooth.

## Proofs

The first theorem follows the proof in `CompactFiniteSmoothness`, with the Lie group density
theorem in place of the Banach-algebra one. Smooth vectors are dense by
`Langlands.Archimedean.lieGroupSmoothDensity`. The average of a smooth vector is smooth
(`CompactSmoothAverage.isSmoothVector_orbitIntegral`). In the finite-dimensional range of
\(T\), the smooth vectors form a subspace, which is closed. Its preimage under \(T\) is
therefore closed and contains the dense set of smooth vectors, so it is all of \(E\).

The main theorem repeats the argument of `isSmoothVector_of_normCompactFinite`. Choose a basis
\(b_1,\dots,b_d\) of the orbit span of \(v\), with continuous coordinate matrices \(\tau\) of
\(K\). Let \(u\) be the coordinate vector of \(v\), and let \(W_i\) be the weight
\(k\mapsto(\tau(k^{-1})u)_i\) (`compactInverseCoordinateWeight`). The averages \(P_i\) of the
\(K\)-orbit with weight \(W_i\) have finite-dimensional range by admissibility
(`finiteDimensional_range_compactWeightedOrbit`). By the first theorem each \(P_i b_i\) is
smooth. At each \(k\in K\) the integrands sum to
\(\sum_i W_i(k)R(k)b_i=R(k)R(k^{-1})v=v\). Since \(\nu\) is a probability measure,
\(v=\sum_iP_ib_i\) is smooth.
