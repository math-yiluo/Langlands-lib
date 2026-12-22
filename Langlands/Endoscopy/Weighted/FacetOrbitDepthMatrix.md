# The orbit depth bound from matrix coordinates of a chart

The module `Langlands.Endoscopy.Weighted.FacetOrbitDepthMatrix` derives the orbit depth
bound for a chart from matrix coordinates of its geometric Lie algebra in which toral
vectors are diagonal and root vectors shift weights. Throughout, `K` is the separable
closure of the local field `F` and `ord` is `LocalField.algebraicExtensionAddValuation F K`.

## Matrix coordinates

`Chart.MatrixRealization M n`, for a chart `M : Chart W P` and a finite index type `n` with
decidable equality, consists of

- weights `weight : n → D.X` whose `ℤ`-span is the whole character lattice (`span`);
- a `K`-linear map `map` from the geometric Lie algebra `Additive (lieKernel M.G K)` to
  `n × n` matrices over `K`;
- matrices `rootMatrix a` for the roots `a : W`, with entries of nonnegative valuation
  (`integral`), and with the entry at `(c, c')` zero unless
  `weight c = weight c' + root a` (`support`);
- the coordinate formula (`expand`):
  `map (M.expand (Y, z)) = diag (Y (weight c))_c + Σ_a z a • rootMatrix a`;
- for every geometric point `g` an invertible matrix `Q` with
  `map (Ad(g) x) = Q * map x * Q⁻¹` for every `x` (`conjugate`).

This is the shape of the Lie algebra of a split group in a faithful representation with a
basis of weight vectors: `weight c` is the weight of the `c`-th basis vector, a toral tangent
vector acts diagonally through its values on the weights, a root vector carries the weight
space of `weight c'` into that of `weight c' + root a`, and the adjoint action is conjugation
by the image of the point. For a split group the representation can be chosen over the
integers, so that the matrices of the root vectors have integral entries.

`MatrixRealizationStatement` asserts that every chart built from words (`Chart.FromWords`)
has matrix coordinates for some finite index type `n : Type`.

## Results

- `Chart.MatrixRealization.entry_bound`: if `Y` satisfies the split depth bound
  `M.splitBound v d Y`, then the entry of `map Y` at `(c, c')` has valuation at least
  `d + v (weight c') - v (weight c)`.
- `Chart.MatrixRealization.orbitDepth`: if `Ad(g) (M.expand (X, 0))` satisfies
  `M.splitBound v d`, then `ord (X χ) ≥ d` for every character `χ`.
- `wordOrbitDepth_of_matrixRealization`: `MatrixRealizationStatement` implies
  `WordOrbitDepthStatement` (module `Langlands.Endoscopy.Weighted.FacetOrbitDepthAmbient`).
- `orbitDepth_of_matrixRealization`: `MatrixRealizationStatement` implies
  `OrbitDepthStatement` (module `Langlands.Endoscopy.Weighted.FacetOrbitDepth`), by
  composing with `orbitDepth_of_words`.

## Proofs

`entry_bound`. Write `Y = M.expand (Y₁, z)` with `(Y₁, z) = M.expand.symm Y`; the split
depth bound says `ord (Y₁ χ) ≥ d` for every `χ` and `ord (z a) ≥ rootDepth v d a =
d - v (root a)`. By `expand`, the entry is `δ_{c c'} Y₁ (weight c) + Σ_a z a * rootMatrix a c c'`.
The diagonal term vanishes off the diagonal and has valuation at least `d` on it. A term of
the sum with `rootMatrix a c c' ≠ 0` has `weight c = weight c' + root a`, so by linearity of `v`
the required bound `d + v (weight c') - v (weight c)` equals `d - v (root a)`, and the term has
valuation `ord (z a) + ord (rootMatrix a c c') ≥ d - v (root a) + 0`. The ultrametric
inequality (`AddValuation.map_add`, `AddValuation.map_le_sum`) combines the terms.

`orbitDepth`. Take `Q` from `conjugate g`. By `expand` with `z = 0`,
`map (M.expand (X, 0))` is the diagonal matrix `Δ` of the values `X (weight c)`, so
`A = map (Ad(g) (M.expand (X, 0))) = Q Δ Q⁻¹`. For each index `c`, the column
`u = Q e_c` is nonzero (applying `Q⁻¹` returns `e_c`), and
`A u = Q Δ e_c = X (weight c) • u`. By `entry_bound` the matrix `A` satisfies the hypothesis of
`Langlands.WeightedValuationEigenvalue.le_eigenvalue` with the weight `c ↦ v (weight c)`,
so `ord (X (weight c)) ≥ d`. Since the weights span `D.X` and `X` is additive,
`Langlands.WeightedValuationEigenvalue.le_of_span` extends the bound to every `X χ`.

`wordOrbitDepth_of_matrixRealization`. Given a chart built from words, choose its matrix
coordinates and apply `orbitDepth`. The hypotheses `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N` of `WordOrbitDepthStatement` are not used.
