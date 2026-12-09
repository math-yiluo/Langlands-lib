# Bases adapted to a chain of subspaces

This module proves that a finite chain of subspaces of a finite-dimensional vector space is
contained in the flag of a single basis. This is the linear-algebra fact behind the statement
that the parahoric subgroups containing a fixed Iwahori subgroup are indexed by the sets of
types of lattices in one periodic lattice chain: a chain of subspaces of the residue space of a
lattice is the image of a chain of lattices, and a basis adapted to the subspaces lifts to a
basis adapted to the lattices.

## Statements

- `Langlands.Algebra.mkFinCons_flag_succ`: for a vector `y`, a submodule `N` with a basis
  `bN : Basis (Fin n) k N`, and the basis `Basis.mkFinCons y bN` of the whole space that puts
  `y` in front of `bN`, the flag of index `i + 1` is `span {y} ⊔ N.subtype '' (bN.flag i)`.
- `Langlands.Algebra.exists_basis_flag_of_isChain`: let `k` be a field and `V` a
  finite-dimensional `k`-vector space with `finrank k V = n`. For every finite set `𝒲` of
  subspaces of `V` that is a chain for inclusion, there is a basis `b : Basis (Fin n) k V`
  such that every `W ∈ 𝒲` equals `b.flag i` for some `i : Fin (n + 1)`, where `b.flag i` is
  the span of the first `i` basis vectors.

## Proof

`mkFinCons_flag_succ`: the flag of index `i + 1` of `Basis.mkFinCons y bN` contains `y` and the
image of the flag of `bN` (Mathlib's `Basis.span_singleton_le_mkFinCons_flag_succ` and
`Basis.map_flag_le_mkFinCons_flag_succ`). Conversely, by `Basis.flag_le_iff` it suffices that
each of the first `i + 1` basis vectors lies in the right-hand side: the vector of index `0` is
`y`, and the vector of index `j + 1` with `j < i` is `bN j`, which lies in `bN.flag i`.

`exists_basis_flag_of_isChain` is proved by induction on `n`, for all spaces `V` of dimension
`n` at once.

- For `n = 0`, every subspace is `⊥ = b.flag 0` for any basis `b`.
- For `n + 1`: if every member of `𝒲` is `⊥`, any basis works. Otherwise let `W₀` be a nonzero
  member of minimal dimension. Since `𝒲` is a chain, `W₀` is contained in every nonzero member
  (a member contained in `W₀` and of at least its dimension equals `W₀`). Choose a nonzero
  `y ∈ W₀` and a complement `N` of the line `k y`; then `finrank k N = n`. The traces
  `W ∩ N` (as subspaces of `N`) of the members of `𝒲` again form a chain, so the induction
  hypothesis gives a basis `bN` of `N` such that each trace is a flag `bN.flag i`. The basis
  `b = Basis.mkFinCons y bN` works: `⊥ = b.flag 0`, and for a nonzero member `W` with
  `W ∩ N = bN.flag i`, `mkFinCons_flag_succ` gives
  `b.flag (i + 1) = k y ⊔ (W ⊓ N) = (k y ⊔ N) ⊓ W = W`, using the modular law
  (`sup_inf_assoc_of_le`, valid because `k y ≤ W`) and `k y ⊔ N = ⊤`.
