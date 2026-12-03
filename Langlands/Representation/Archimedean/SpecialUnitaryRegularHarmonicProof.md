# Proof that harmonic forms with regular coefficients for `SU(p, n - p)` are concentrated in degree `p (n - p)`

The theorem `Langlands.Archimedean.specialUnitaryRegularHarmonic` proves
`Langlands.Archimedean.SpecialUnitaryRegularHarmonicStatement`. Let `p ≤ n` and let `σ` be an
irreducible finite-dimensional representation of `𝔰𝔩_n(ℂ)` of
regular highest weight. Let `f` be an alternating `i`-form on `𝔰𝔩_n(ℂ)` with values in the
representation space. Suppose `f` vanishes when an argument lies in `𝔨`, is killed by the Koszul
differentials of `𝔭⁺` and `𝔭⁻`, and is killed by the two contractions `∂^♮`, `∂̄^♮`. Then `f = 0`
unless `i = p (n - p)`.

## Proof

The theorem applies `specialUnitaryRegularHarmonic_of_unitaryTrick` from
`SpecialUnitaryRegularHarmonicForms` to `specialLinearUnitaryTrick` from
`SpecialLinearUnitaryTrickProof`. Weyl's unitary trick gives an inner product for which
`𝔰𝔲(n)` acts by skew-Hermitian operators. The reduction uses this inner product to give an
algebraic version of the Kostant argument on the values of `f`.

The supporting modules develop the argument in dependency order.

- `WeightMajorizationSquare` proves the squared-norm inequality for majorization of integer
  vectors and its equality criterion. It defines `blockRank A i` as the number of indices
  after `i` in the order that puts `A` first and keeps the usual order within each block.
  It defines `tupleWeight` as the weight of a tuple of matrix units.
- `GLMatrixUnitFamily` studies operator families satisfying the matrix-unit relations of
  `𝔤𝔩_n`. It defines the weight spaces, block Casimir operators, highest weight spaces,
  lowering spans and block isotypic components, and proves orthogonality for unitary families.
- `SpecialLinearRegularWeights` gives majorization bounds for finite-dimensional unitary
  `𝔤𝔩_n` families spanned by weight spaces dominated by a weight `l`. It computes the full
  Casimir scalar on a highest weight vector and defines `IsRegularWeightFamily`.
- `SpecialLinearGLExtension` extends `σ` to such a family on `𝔤𝔩_n`
  (`exists_isRegularWeightFamily`).
- `KoszulSlotOperators` defines the action on each slot of a form and the inner product of forms.
- `KoszulKostantIdentity` computes an analogue of Kostant's Laplacian. When the full Casimir
  acts on the coefficients by a scalar, `kostantOp` acts by that scalar on forms supported
  on the pairs in `A × Aᶜ` and killed by `∂` and `∂^♮`.
- `FormWeightProjection` projects forms onto weight components.
- `KoszulHarmonicCore` shows that the values of such forms lie in `isoSum A _ l r`, the sum of
  the isotypic components for the block `A` of highest weight `l ∘ π`, over the permutations `π`
  with `∑_{a ∈ A} (blockRank A a - blockRank univ (π a)) = r`. Two such sums for `A` and `Aᶜ`
  meet only in `0` unless `r + t = #A * #Aᶜ`.
- `KoszulFormRestriction` passes from forms on `𝔰𝔩_n(ℂ)` to forms on tuples of matrix units.
- `SpecialUnitaryRegularHarmonicForms` applies the result to `𝔭⁺` (block `A = {a < p}`) and
  `𝔭⁻` (block `Aᶜ`) to obtain the reduction to the unitary trick.
