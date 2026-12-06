# Real-place cohomological constituents in the unitary quotient

The Harris matrix group is defined for all `n : ℕ`. For `n ≥ 1` its distinguished factor is `U(n−1,1)` with `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and all factors are trivial for `n = 0`.

`CentralSimpleUnitaryData.harrisUnitaryArchimedeanAction` writes an infinite adelic representation in the Harris matrix chart by precomposing with the inverse continuous group equivalence. Suppose `n ≥ 2`, the algebra of the datum is division, and the rational unitary group is connected reductive. Given a continuous, unitary, topologically irreducible Hilbert representation of the infinite adelic factor and a nonzero bounded intertwiner into the canonical adelic quotient with image in `T₀`, `exists_harrisUnitaryArchimedeanEmbedding_of_intertwiner` equips its compact-finite vectors with a differentiated irreducible Harish-Chandra module. The restriction of the intertwiner realizes it as `IsUnitaryArchimedeanEmbedding` in `T₀`.

`exists_harrisUnitaryArchimedeanCohomology_of_hasTrace` uses an irreducible finite-dimensional coefficient system and its assembled real-place unitary test. A nonzero trace against that test in the charted Hilbert representation gives nonzero relative cohomology in some degree `q ≤ 2 * (n - 1)` of the embedded module with those coefficients. The measure for the trace is the product of the distinguished Haar measure and the definite-place Haar measures in the Harris product chart.

## Proof

Finite-level localization yields a nonzero bounded intertwiner into the `L²` of a compact real quotient. The compact-finite realization identifies the compact-finite vectors with the Matsushima summand's smooth constituent. The transported Lie action gives the Hilbert derivative and forms a Harish-Chandra module. Pulling back an invariant submodule along the compact-finite equivalence uses its compact and Lie equivariance and transfers irreducibility from the summand.

The original bounded intertwiner has closed invariant kernel. Topological irreducibility and nonvanishing give injectivity, and the real chart agrees with the infinite adelic insertion. Compact equivariance follows from the original intertwining identity. The bounded linear chain rule carries the Hilbert derivative into the adelic `L²`, which gives the required embedding. The cohomology assertion follows from `HarrisClozelArchimedeanTests.exists_nontrivial_cohomology_of_hasTrace` applied to the same differentiated action.
