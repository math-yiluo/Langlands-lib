# Block conjugation from a coprime factorization of an annihilating polynomial

Module `Langlands.Representation.Jacquet.CoprimeBlockConjugation`, namespace
`Langlands.Jacquet`.

## Statement

`CoprimeBlockConjugationStatement` (universes `u` for `K`, `v` for `L`, `w` for the index
type `ι`) concerns a ring homomorphism `φ : K →+* L` of fields, `A ∈ GL_n(K)` and a family
`Q : ι → K[X]` indexed by a finite linearly ordered type. Assume

- the `Q i` are pairwise coprime (`Pairwise (IsCoprime on Q)`);
- `aeval A (∏ i, Q i) = 0`;
- every `Q i` is nonzero, and its image `(Q i).map φ` splits over `L` (`Polynomial.Splits`)
  and has a duplicate-free multiset of roots.

Then there are a block shape `B` of `n`, a strictly increasing map
`σ : Fin B.length → ι`, `P ∈ GL_n(K)`, `h ∈ GL_n(L)` and `d : Fin n → Lˣ` such that

- `P⁻¹ * A * P` lies in the block Levi `B.leviSubgroup K`;
- `h` lies in the block Levi `B.leviSubgroup L`;
- `h⁻¹ * GeneralLinearGroup.map φ (P⁻¹ * A * P) * h = Iwasawa.diagonalUnits d`;
- for every coordinate `x`, `d x` is a root of `(Q (σ (B.coordinateBlock x))).map φ`.

The theorem `coprimeBlockConjugation` proves the statement, and
`exists_conj_diagonal_of_isCoprime` is the same result with the data as explicit arguments.

In words: the blocks of `B` are the factors `Q i` with nonzero kernel `ker Q_i(A)`, listed in
the order of `ι`; on the `j`-th block, `P⁻¹AP` acts as `A` on `ker Q_{σ j}(A)`; and since
`Q_{σ j}` has distinct roots in `L`, each block becomes diagonal over `L`, with eigenvalues
among the roots of `Q_{σ j}`. Indices `i` with `ker Q_i(A) = 0` contribute no block, so `σ`
need not be surjective.

## Intermediate results

The module also proves:

- `ker_aeval_prod_eq_iSup`: for an endomorphism `T` and polynomials `Q i` pairwise coprime
  on a finite set `s`, `ker (∏_{i ∈ s} Q i)(T) = ⨆_{i ∈ s} ker Q_i(T)`.
- `isInternal_ker_aeval`: if the `Q i` are pairwise coprime and `(∏ Q i)(T) = 0`, the
  kernels `ker Q_i(T)` form an internal direct sum (`DirectSum.IsInternal`).
- `apply_mem_ker_aeval`: `ker p(T)` is `T`-invariant.
- `exists_blockShape_basis`: an internal direct sum `W` of a finite-dimensional space of
  dimension `n`, indexed by a finite linear order, gives a block shape `B` of `n`, a strictly
  increasing `σ` and a basis `b` indexed by `Fin n` such that the basis vectors of the
  `j`-th block lie in `W (σ j)` and the `b`-coordinates of a vector of `W (σ j)` vanish
  outside the `j`-th block. The blocks are the nonzero summands in increasing order, with
  their dimensions as sizes.
- `exists_conj_eq_toMatrixAlgEquiv`: for a basis `b` of `Kⁿ`, the matrix `P` whose columns
  are the vectors of `b` satisfies `P⁻¹ A P = toMatrixAlgEquiv b (toLinAlgEquiv' A)`, the
  matrix of `A` in the basis `b`.
- `aeval_leviEmbedding_apply_same`: a polynomial evaluated at a block diagonal matrix has the
  evaluations at the blocks as its diagonal blocks.
- `aeval_map_matrix`: `aeval (M.map φ) (p.map φ) = (aeval M p).map φ`.
- `map_leviEmbedding`: `GeneralLinearGroup.map φ` commutes with the block Levi embedding.
- `leviEmbedding_diagonalUnits`: the block Levi embedding of diagonal blocks is the diagonal
  matrix of the concatenated entries.
- `exists_conj_leviEmbedding_of_isCoprime`: under the first two hypotheses above, there are
  `B`, a strictly increasing `σ`, `P ∈ GL_n(K)` and `m` in the product Levi with
  `P⁻¹ A P = B.leviEmbedding K m` and `aeval (m j) (Q (σ j)) = 0` for every block `j`.
- `exists_conj_diagonal_of_splits`: if `N ∈ GL_k(K)` satisfies `aeval N Q = 0` for a nonzero
  split `Q` with duplicate-free roots, then `P⁻¹ N P = Iwasawa.diagonalUnits d` for some
  `P ∈ GL_k(K)` and units `d x` that are roots of `Q`.

## Proof

`ker_aeval_prod_eq_iSup` is induction on `s`, using Mathlib's
`sup_ker_aeval_eq_ker_aeval_mul_of_coprime` and that `Q a` is coprime to the product of the
other factors (`IsCoprime.prod_right`). For `isInternal_ker_aeval`, the sum of all kernels
is `ker 0 = ⊤`, and the kernel of `Q i` is disjoint from the sum of the others, which is the
kernel of their product, by Mathlib's `disjoint_ker_aeval_of_isCoprime`.

For `exists_blockShape_basis`, the nonzero summands form a finset `s` of `ι`, enumerated in
increasing order by `Finset.orderIsoOfFin`. The collected basis
`DirectSum.IsInternal.collectedBasis` of the summands, indexed by `Σ i, Fin (dim W i)`, is
reindexed first by the block coordinates `B.Index` and then by `Fin n` via `B.indexEquiv`;
the two properties are `collectedBasis_mem` and `collectedBasis_repr_of_mem_ne`.

For `exists_conj_leviEmbedding_of_isCoprime`, let `T` be the endomorphism of `Kⁿ` given by
`A` and `b` the basis from `exists_blockShape_basis` for the kernels `ker Q_i(T)`. The
matrix of `T` in `b` has entry `b.repr (T (b z)) x` at `(x, z)`. Since `T (b z)` stays in
the summand of `b z`, this entry vanishes when `x` and `z` lie in different blocks, so the
conjugate `P⁻¹ A P` from `exists_conj_eq_toMatrixAlgEquiv` lies in the block Levi
(`mem_leviSubgroup_of_apply_eq_zero`). Its `j`-th block `m j` satisfies
`Q_{σ j}(m j) = 0`: by `aeval_leviEmbedding_apply_same` the entries of `Q_{σ j}(m j)` are
entries of the matrix of `Q_{σ j}(T)` in `b`, and `Q_{σ j}(T)` kills the basis vectors of
the `j`-th block.

For `exists_conj_diagonal_of_splits`, `Splits.eq_prod_roots` and duplicate-free roots give
`Q = c · ∏_{r} (X - r)` over the distinct roots `r` with `c ≠ 0`, so the product of the
pairwise coprime factors `X - r` (`pairwise_coprime_X_sub_C`) annihilates `N`. Ordering the
finite set of roots arbitrarily and applying `exists_blockShape_basis` to the eigenspaces
`ker (N - r)` gives a basis of eigenvectors, in which the matrix of `N` is diagonal with
roots of `Q` as entries. These entries are nonzero because the determinant of the
invertible conjugate is their product (`Matrix.det_diagonal`).

For the statement, apply `exists_conj_leviEmbedding_of_isCoprime`, then
`exists_conj_diagonal_of_splits` to each block `GeneralLinearGroup.map φ (m j)`, which is
annihilated by `(Q (σ j)).map φ` by `aeval_map_matrix`. Let `h` be the block Levi
embedding over `L` of the diagonalizing matrices. By `map_leviEmbedding` and the fact that
the block Levi embedding is a group homomorphism, `h⁻¹ φ(P⁻¹AP) h` is the block Levi
embedding of the diagonal blocks, which is diagonal by `leviEmbedding_diagonalUnits`.

## Source and provenance

`isInternal_ker_aeval` is the primary decomposition theorem of linear algebra for pairwise
coprime factors of an annihilating polynomial, and `exists_conj_diagonal_of_splits` is the
standard fact that an endomorphism annihilated by a split polynomial with distinct roots is
diagonalizable. The statement holds for any field homomorphism `φ : K →+* L`; its intended
use is a nonarchimedean local field `K` with a splitting extension `L`. There, grouping the
irreducible factors of the characteristic polynomial of a regular semisimple `A` by the
absolute value of their roots yields pairwise coprime `Q i` indexed by those absolute values,
and the result conjugates `A` into a standard block Levi with one block for each absolute
value, in increasing order, whose blocks are diagonalized over `L` by a Levi element. This is
the shape in which a regular semisimple element enters Casselman's Lemma 2.1
(W. Casselman, *Characters and Jacquet Modules*, Math. Ann. 230 (1977), printed p. 102) in
the proof of Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in *Harmonic Analysis on Reductive Groups*, Progr. Math. 101,
Birkhäuser (1991), §3, Proposition 4. The proofs here are written directly from these linear
algebra facts and Mathlib's kernel lemmas.
