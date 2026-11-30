# Compact subgroups of a local general linear group are conjugate into the integral subgroup

Module `Langlands.Global.FiniteAdelicGL.CompactConjugateIntegral`, namespace
`Langlands.Global.FiniteAdelicGL`.

Let `K` be a number field, `v` a finite place, `K_v = FiniteCompletion K v` the completion and
`𝒪_v = v.adicCompletionIntegers K` its valuation ring. `FiniteLocalGL K n v` is `GL_n(K_v)`, and
`localIntegral K n v` is its open subgroup `GL_n(𝒪_v)` of the matrices `g` such that `g` and `g⁻¹`
have entries in `𝒪_v` (`mem_localIntegral`, in `Langlands.Global.FiniteAdelicGL.LocalFactor`).
The module proves that every compact subgroup `H` of `GL_n(K_v)` is conjugate into `GL_n(𝒪_v)`.

| Declaration | Kind | Source |
| --- | --- | --- |
| `orbitLattice` | definition | internal |
| `single_mem_orbitLattice` | theorem (proved) | internal |
| `mulVec_mem_orbitLattice` | theorem (proved) | internal |
| `mulVec_single_eq_sum` | theorem (proved) | internal |
| `orbitLattice_fg` | theorem (proved) | internal |
| `isLattice_orbitLattice` | theorem (proved) | internal |
| `exists_conj_mem_localIntegral` | theorem (proved) | internal; standard lattice argument |

## Statements

- `orbitLattice H`, for a subgroup `H` of `GL_n(K_v)`, is the `𝒪_v`-submodule of `K_v^n` spanned
  by the columns `k e_j` of the elements `k ∈ H` (`e_j = Pi.single j 1` the standard basis).
- `single_mem_orbitLattice H j`: `e_j ∈ orbitLattice H` (take `k = 1`).
- `mulVec_mem_orbitLattice H hk hw`: for `k ∈ H` and `w ∈ orbitLattice H`, `k w ∈ orbitLattice H`.
- `mulVec_single_eq_sum M j`: the column `M e_j` is `∑_l M l j • e_l`.
- `orbitLattice_fg H hH`: for compact `H`, `orbitLattice H` is a finitely generated
  `𝒪_v`-module.
- `isLattice_orbitLattice H hH`: for compact `H`, `orbitLattice H` is an `𝒪_v`-lattice in `K_v^n`
  in the sense of Mathlib's `Submodule.IsLattice`: finitely generated, with `K_v`-span all of
  `K_v^n`.
- `exists_conj_mem_localIntegral H hH`: for every compact subgroup `H` of `GL_n(K_v)` there is
  `g ∈ GL_n(K_v)` with `g⁻¹ k g ∈ GL_n(𝒪_v)` for all `k ∈ H`.

## Proofs

*Stability* (`mulVec_mem_orbitLattice`). The `𝒪_v`-linear map `w ↦ k w` sends each generator
`k' e_j` to the generator `(k k') e_j`, since `k k' ∈ H`; hence it sends the span into itself
(`Submodule.span_le`).

*Finite generation* (`orbitLattice_fg`). `H` is a compact space and `U = GL_n(𝒪_v) ∩ H` is an
open subgroup of `H`, so `H/U` is finite (`Subgroup.quotient_finite_of_isOpen`). Choose
representatives `rep c` of the cosets `c ∈ H/U`. The orbit lattice equals the span of the finite
set of columns `rep c e_l`: one inclusion is clear; for the other, an element `k ∈ H` is
`rep c · u` with `c` its coset and `u ∈ U` (`QuotientGroup.mk_out_eq_mul`), and
`k e_j = rep c (u e_j) = ∑_l u l j • rep c e_l` by `mulVec_single_eq_sum`, with every `u l j ∈ 𝒪_v`.
The span of a finite set is finitely generated (`Submodule.fg_span`).

*Lattice* (`isLattice_orbitLattice`). The `K_v`-span contains every `e_j`
(`single_mem_orbitLattice`), which span `K_v^n`.

*Conjugation* (`exists_conj_mem_localIntegral`). Since `𝒪_v` is a principal ideal domain, the
lattice `Λ = orbitLattice H` is free of rank `n` (`Submodule.IsLattice.finrank_of_pi`); choose an
`𝒪_v`-basis `b` of `Λ` (`Module.finBasisOfFinrankEq`). Its image `bF` in `K_v^n` is a `K_v`-basis
(`Module.Basis.extendOfIsLattice`). Let `g` be the change-of-basis matrix from the standard basis
`e` to `bF`, that is the matrix whose columns are the vectors `bF j`; its inverse is the matrix of
`bF`-coordinates. Two facts:

1. The `bF`-coordinates of every vector of `Λ` are in `𝒪_v`: they are the images of its
   `b`-coordinates (`Module.Basis.repr_sum_self` on the expansion `w = ∑_l b.repr w l • bF l`).
2. The entry `(g⁻¹ k g) i j` is the `i`-th `bF`-coordinate of `k (bF j)`, since `g e_j = bF j`
   and `g⁻¹ w` is the coordinate vector of `w`.

For `k ∈ H`, `bF j ∈ Λ` and `Λ` is `H`-stable, so `k (bF j) ∈ Λ`, and by (1) and (2) all entries of
`g⁻¹ k g` are in `𝒪_v`. Applied to `k⁻¹ ∈ H`, the same holds for
`(g⁻¹ k g)⁻¹ = g⁻¹ k⁻¹ g`. Hence `g⁻¹ k g ∈ GL_n(𝒪_v)` by `mem_localIntegral`.

## Provenance

The result and its proof are internal to the Library: the standard lattice argument showing that a
compact subgroup of `GL_n` of a non-archimedean local field stabilizes a lattice, hence lies in a
conjugate of `GL_n(𝒪_v)`. The Mathlib inputs are the structure of lattices over a principal ideal
domain (`Mathlib.Algebra.Module.Lattice`) and finiteness of the index of open subgroups of compact
groups.
