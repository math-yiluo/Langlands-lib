# Proof of the split depth bound for geometric conjugates of toral vectors

The module `Langlands.Endoscopy.Weighted.FacetOrbitDepthProof` proves
`OrbitDepthStatement` (module `Langlands.Endoscopy.Weighted.FacetOrbitDepth`): if a
geometric conjugate `Ad(g) (M.expand (X, 0))` of a toral vector of a chart `M`
normalized by words satisfies the split depth bound of depth `d`, then every character
value `X χ` has valuation at least `d`.

- `integralModel : IntegralModelStatement`. For a chart `M` built from words, take the
  Chevalley group `M.p.toSplitPinning.chevalleyGroup` over the separable closure (module
  `Langlands.GroupScheme.SplitExistence.PinnedChevalleyModel`). Its root matrices
  `Chart.modelRoot` for the pinned comparison `chevalleyIso` have integer entries, so
  entries of nonnegative valuation, by `Chart.FromWords.ord_lieMat_raw` (module
  `Langlands.Endoscopy.Weighted.FacetWordIntegrality`).
- `orbitDepth : OrbitDepthStatement` is `orbitDepth_of_integralModel integralModel`
  (module `Langlands.Endoscopy.Weighted.FacetOrbitDepthModel`).

## The route

The proof is a representation-theoretic version of the calculation of Waldspurger,
*Endoscopie et changement de caractéristique*, Lemma 3.2(ii): instead of
triangularizing, it reads the conjugate in a faithful representation of a Chevalley
model in which the split torus acts diagonally.

1. `Langlands.Endoscopy.Weighted.FacetOrbitDepthAmbient`: `orbitDepth_of_words` reduces
   `OrbitDepthStatement`, for a chart normalized by words, to `WordOrbitDepthStatement`,
   the same bound for charts built from words.
2. `Langlands.Endoscopy.Weighted.FacetOrbitDepthMatrix`: matrix coordinates
   `Chart.MatrixRealization` of a chart (weights spanning the character lattice, toral
   vectors diagonal, root vectors integral with entries only where the weights differ by
   the root, adjoint action by conjugation) give the bound,
   `orbitDepth_of_matrixRealization`. The conjugate `A = Q Δ Q⁻¹` of the diagonal matrix
   `Δ` of the values `X (weight c)` has the column `Q e_c` as an eigenvector with
   eigenvalue `X (weight c)`, and the split depth bound gives the weighted entry bounds of
   `Langlands.LinearAlgebra.WeightedValuationEigenvalue.le_eigenvalue`, which bound the
   valuation of every eigenvalue below by `d`; `le_of_span` passes from the weights to all
   characters.
3. `Langlands.Endoscopy.Weighted.FacetOrbitDepthModel`: a Chevalley model of the pinning
   of a chart gives these matrix coordinates, except for the integrality of the root
   matrices.
4. `Langlands.Endoscopy.Weighted.FacetWordIntegrality`: for a chart built from words the
   root matrices in every Chevalley model are integer matrices.

The rank and prime hypotheses of `OrbitDepthStatement` (`WaldspurgerGood` and the bound
on `Module.finrank ℤ D.X`) are not used.
