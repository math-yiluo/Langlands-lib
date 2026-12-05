# Symmetrizers and odd entries of the non-symplectic Cartan matrices

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.CartanFacts` extracts from
the classification of finite Cartan matrices the two combinatorial inputs of the bilinear
torus cover (`BilinearModel`) outside symplectic type:

- a symmetrizer `Q`, with `Q_i M_{ij} = Q_j M_{ji}`, equal to `1` except at short indices;
- an odd entry in every row.

## Short indices

`ShortIdx M i` is an inductive predicate on the indices of an integral matrix:

- `simple`: some `j` has `|M_{ij}| < |M_{ji}|`;
- `bond`: `M_{ij} = M_{ji} = -1` for some short index `j`.

For a Cartan matrix the first clause says that `α_i` is shorter than its neighbour `α_j`. The
second says that `α_i` is joined to a short simple root by a simple bond, and simple roots
joined by such a bond are conjugate under the Weyl group. The module
`Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Realization` uses this to show that a
short index is not long in the sense of `PinnedHigherRankMatsumotoExtensionStatement` (`not_long_of_shortIdx`).
`ShortIdx.of_hasCartanMatrix` transports the predicate along a numbering `e` with
`M i j = N (e i) (e j)` (the Library's `HasCartanMatrix`).

`CartanData M` collects a symmetrizer `Q` with `Q i ≠ 1 → ShortIdx M i` and an odd entry in
every row. `CartanData.of_hasCartanMatrix` transports it along a numbering.

## The families

The Cartan matrices are those of Mathlib (`CartanMatrix.A`, `B`, `C`, `D`, `E`, `F₄`, `G₂`).

- `cartanData_A` (`n ≥ 2`), `cartanData_D` (`n ≥ 4`), `cartanData_E` (`n ≥ 4`): the matrices
  are symmetric, so `Q = 1` works. A neighbour with entry `-1` is exhibited in each row: the
  next index, the previous one, or the branch node. The entries are evaluated with
  `split_ifs` and `omega`.
- `cartanData_B` (`n ≥ 3`): `Q = 2` at the short index `n-1` and `1` elsewhere. The short index
  is witnessed by `n-2`, since `|B_{n-1,n-2}| = 1 < |B_{n-2,n-1}| = 2`. Every row has the entry
  `-1` at index `1` (row `0`) or at the previous index.
- `cartanData_F₄`: `Q = (1,1,2,2)`. Index `2` is short through index `1`, and index `3`
  through a simple bond to index `2`. These are checked with `decide`.
- `cartanData_G₂`: `Q = (1,3)`. Index `1` is short through index `0`.
- `shortIdx_C`: in `C_n`, every index `k` with `k + 1 < n` is short. The index `n-2` is short
  through `n-1`, and the others are joined to it by a chain of simple bonds. This is used in
  symplectic type.
- `hasCartanMatrix_C_two_of_B_two`: `B_2` is `C_2` after exchanging the two indices
  (`Fin.revPerm`).

## The theorem

`cartanData_of_not_symplectic`: let `M` be an indecomposable finite Cartan matrix with at least
two indices that is not of type `C_n` for any `n ≥ 2`. Then `CartanData M`. The proof applies
the Library's classification `Langlands.LinearAlgebra.finiteCartanClassification`, which gives
an exact numbering by one of the nine families. Type `C_n` is excluded by hypothesis, and so is
`B_2` (through `C_2`). `A_n` has `n ≥ 2` by the rank hypothesis. The remaining families are
handled above.
