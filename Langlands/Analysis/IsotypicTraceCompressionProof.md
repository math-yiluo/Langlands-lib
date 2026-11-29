# Trace compression in a Hilbert multiplicity space

The module `Langlands.Analysis.IsotypicTraceCompressionProof` proves
`Langlands.Analysis.OperatorIdeals.IsotypicTraceCompressionStatement` as the theorem
`Langlands.Analysis.OperatorIdeals.isotypicTraceCompression`, with the universe parameters
`uG`, `uH` and `uE` of `G`, `H` and `E` free. The proof follows the multiplicity model described
in the Markdown of `Langlands.Analysis.IsotypicTraceCompressionStatement` (Folland 2015,
Theorems 3.5 and 7.11 and the proof of Theorem 7.17), but it never builds the tensor product
`H ⊗ M`: it works with the evaluation maps directly.

## The multiplicity space

Write `M = boundedIntertwiners σ π`. Topological irreducibility makes `H` nontrivial, so it has
a unit vector `v`. Schur's lemma for unitary actions,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`, makes every bounded intertwiner from
`σ` to itself a scalar. With this, `boundedIntertwinerEvaluationIsometry` makes evaluation at
`v` a linear isometry from `M` to `E`. Let `R` be its range. `M` is complete because it is
closed (`isClosed_boundedIntertwiners`), so `R` is complete, hence closed, and evaluation at
`v` is a linear isometric equivalence `M ≅ R`. For `x : H`, write `J_x : R → E` for evaluation at `x` after the inverse
identification `R ≅ M`; so `J_x r = T x` where `T ∈ M` is the intertwiner with `T v = r`, and
`J_v r = r`.

For intertwiners `T, T'` the operator `T* T'` commutes with `σ`
(`adjoint_mem_boundedIntertwiners`), so it is a scalar `c`. Evaluating at `v` identifies `c`
with the inner product in `R`. This gives the Gram identity
`⟪J_x r, J_y s⟫ = ⟪x, y⟫ ⟪r, s⟫`.

## The projection `Q`

Every bounded `Y` commuting with `π` maps `R` into itself: if `r = T v`, then `Y r = (Y ∘ T) v`
and `Y ∘ T ∈ M`. The adjoint of `Y` also commutes with `π`, by
`adjoint_mem_boundedIntertwiners` for `π` and `π`, so it maps `R` into itself too.
`Langlands.Analysis.commute_starProjection_of_invariant` then shows that the orthogonal
projection onto `R` commutes with `Y`. This projection is the witness `Q`. It is chosen before
`A`, `X` and `Y`.

## The case `A = 0`

The hypothesis `X (T x) = T (A x)` puts every vector `T x` in the closed kernel of `X` when
`A = 0`. These vectors span a dense subspace, so `X = 0`.

## The trace identity

Let `Y` commute with `π`, with `A ≠ 0` and `A` and `X Y` trace class. Let `B : R → R` be the
restriction of `Y`. Since `Y ∘ T` is the intertwiner sent to `B r` when `T v = r`, one has
`Y J_x = J_x B`, and the hypothesis on `X` gives `X J_x = J_(A x)`. So
`X Y J_x = J_(A x) B`.

Choose `x` with `A x ≠ 0` and put `α = ⟪A x, A x⟫ ≠ 0`. By the Gram identity the compression
`J_(A x)* (X Y) J_x` equals `α B`. Trace-class operators are stable under sandwiching with
bounded operators between different spaces (`isTraceClass_sandwich`) and under scalars
(`isTraceClass_smul`), so `B` is trace class. The operator `Q Y` equals
`ι ∘ B ∘ P`, where `ι : R → E` is the inclusion and `P : E → R` the orthogonal projection, since
`Q Y = Y Q`. Rectangular cyclicity (`operatorTraceCyclicity`) and `P ∘ ι = id` show that `Q Y` is
trace class and `operatorTrace (Q * Y) = operatorTrace B`.

Choose Hilbert bases `a` of `H` and `b` of `R`. By the Gram identity the vectors
`w (i, k) = J_(a i) (b k)` are orthonormal. A vector `z` orthogonal to all of them satisfies
`⟪z, J_x r⟫ = 0` for all `x` and `r`: a bounded functional vanishing on a Hilbert basis vanishes,
applied first in `r` and then in `x`. So `z` is orthogonal to every `T x`, and the density
hypothesis gives `z = 0`. Hence `w` is a Hilbert basis of `E`
(`HilbertBasis.mkOfOrthogonalEqBot`).

`operatorTraceBasis` computes each of `operatorTrace (X * Y)`, `operatorTrace A` and
`operatorTrace B` as an absolutely convergent diagonal sum, in the bases `w`, `a` and `b`. The
diagonal entry of `X Y` at `(i, k)` is
`⟪J_(a i) (b k), J_(A (a i)) (B (b k))⟫ = ⟪a i, A (a i)⟫ ⟪b k, B (b k)⟫`.
Absolute summability lets the sum over `ι × κ` be computed as an iterated sum, and the summable
multiplication rules for `tsum` give
`operatorTrace (X * Y) = operatorTrace A * operatorTrace B = operatorTrace A * operatorTrace (Q * Y)`.

## Scope

The proof uses only the algebraic intertwining relations, adjoints and the Library's Schur lemma
and trace-ideal results. It puts no topology on `G` and no continuity condition on the actions,
exactly as the statement does. If `E = 0`, every operator on `E` is zero and the identity holds
trivially; the proof needs no separate case for it.
