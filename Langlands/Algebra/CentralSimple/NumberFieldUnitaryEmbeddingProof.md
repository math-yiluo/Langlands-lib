# The local–global principle for unitary embeddings over number fields

`Langlands.CentralSimple.numberFieldUnitaryEmbedding.{u}` proves
`Langlands.CentralSimple.NumberFieldUnitaryEmbeddingStatement.{u}` for every universe `u`.
The local embeddings at all places of `F` give an `E`-algebra embedding of `P` into `B`
that intertwines the involutions. [Statement](NumberFieldUnitaryEmbeddingStatement.md)

The Lean term applies `numberFieldUnitaryEmbeddingReduction` to four theorems. The reduction
uses them as follows. [Reduction](NumberFieldUnitaryEmbeddingReduction.md)

- `numberFieldLocalGlobalEmbedding` gives an `E`-algebra embedding
  `ε : P →ₐ[E] B` from the local embeddings after forgetting the involutions.
- `maximalSubfieldConjugacy` gives conjugacy and self-centralization over `F` and each
  completion of `F`. Over `F`, the reduction uses these facts and Hilbert's Theorem 90 to
  find a symmetric twisting unit `t` with `τ(ε(p)) = t ε(σ p) t⁻¹`. At each completion,
  conjugacy supplies a fixed local unit `a_v` with `(1 ⊗ t) ε_v(a_v) = h_v τ_v(h_v)`.
- `numberFieldUnitaryEmbeddingClass` uses global reciprocity for quadratic norm classes
  to obtain a nonzero `a ∈ P^σ` such that `t ε(a)` has the form `h_v τ_v(h_v)` at every
  completion.
- `numberFieldLandherr` gives a global unit `x` with `t ε(a) = x τ(x)`. The reduction
  conjugates `ε` by `τ(x)` to obtain the required intertwining identity.

The target is the number-field case of Theorem 4.1 in Prasad and Rapinchuk,
*Local-global principles for embedding of fields with involution into simple algebras with
involution*, Comment. Math. Helv. 85 (2010), arXiv:0806.0596v5, p. 13. The reduction
follows Proposition 3.1 and the equivalence in Theorem 3.2 for the twisting argument.
