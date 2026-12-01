# Star-closed polar matrix groups and an Iwasawa-type factorization

Module `Langlands.Group.StarPolarIwasawa` (namespace `Langlands.Group.StarPolarCyclic`) defines
star-closed polar groups of complex matrices and proves the structural facts used to find
compact cyclic vectors in their Kronecker test representations
(`Langlands.Group.StarPolarCompactCyclic`).

## The definition

`IsStarPolar S`, for a set `S` of `ι × ι` complex matrices (`ι` finite), is the conjunction of:

- `S` is a group of invertible matrices (`one_mem`, `mul_mem`, `isUnit`, `inv_mem`);
- `S` is stable under conjugate transpose (`star_mem`);
- `S` is closed among invertible matrices: an invertible matrix in the closure of `S` lies in `S`
  (`closed`);
- polar decomposition inside `S`: every `g ∈ S` has a unitary `k ∈ S` with `g * star k` positive
  definite (`polar`).

The groups of real or complex points of a reductive group in a closed self-adjoint matrix
realization are of this kind; see `Langlands.Group.StarPolarRealization` and
`Langlands.Global.InfiniteAdelicStarPolarRealization`.

## Results

- `isCompact_unitaryGroup`; `IsStarPolar.isCompact_inter_unitary`: the unitary elements of a
  star-closed polar group form a compact set (closed in the compact unitary group, by `closed`).
- `commute_of_posDef_of_commute_mul_self`: a positive definite `p` commutes with every matrix
  commuting with `p * p` (since `p = √(p²)` by the continuous functional calculus).
- `IsStarPolar.inter_commute`: for Hermitian `D`, the elements of `S` commuting with `D` form a
  star-closed polar group. For the polar property, if `g` commutes with `D`, then so does
  `g * star g = p²`, where `p = g * star k`, hence so does `p`, and so does `k = p⁻¹ g`.
- `IsStarPolar.conj`: for unitary `U`, the conjugate `conjSet U S = {x | U x U⋆ ∈ S}` is a
  star-closed polar group.
- **Iwasawa-type factorization** `IsStarPolar.exists_unitary_mul_upper`: if `S` contains a positive
  real diagonal matrix `D = diag(w)`, every `g ∈ S` is `k * b` with `k ∈ S` unitary, `b ∈ S`, and
  `b i j = 0` whenever `w i < w j`. Proof: polar decomposition of `Dᵐ g⋆ ∈ S` gives unitary
  `kₘ ∈ S` with `kₘ g Dᵐ = Dᵐ (kₘ g)⋆`, which bounds the entry `(kₘ g) i j` by a constant times
  `(w i / w j)ᵐ`; a convergent subsequence of the `kₘ` (compactness of the unitary part) has a
  limit `k₀` with `(k₀ g) i j = 0` for `w i < w j`, and `g = k₀⋆ (k₀ g)`.
- `leviPart w b` keeps the entries of `b` between indices of equal weight. `leviPart_commute`: it
  commutes with `diag(w)`. `IsStarPolar.leviPart_mem`: if `b ∈ S` has `b i j = 0` for `w i < w j`,
  then `leviPart w b ∈ S`, as the limit of `D⁻ᵐ b Dᵐ ∈ S` (invertible, so `closed` applies).
- `isWeightUnitriangular_inv_leviPart_mul`: for such `b` with invertible `leviPart w b`, the
  matrix `(leviPart w b)⁻¹ * b` is weight-unitriangular for `w`
  (`Langlands.Group.StarPolarCyclic.IsWeightUnitriangular`).

## Provenance

This is derived content. `IsStarPolar` abstracts the properties of a linear group used in the
proof of Theorem 8.1 in A. W. Knapp, *Representation theory of semisimple groups: an overview
based on examples*, Princeton Mathematical Series 36 (1986), registered
`knapp-1986-representation-theory-semisimple-groups`: the Cartan (polar) decomposition with
maximal compact subgroup `K` = the unitary elements, and the Iwasawa decomposition `G = K A N`
used in step (2) (printed p. 206, PDF p. 220). The factorization `g = k * b` above is the
matrix analogue of `G = K (A N)` relative to one positive diagonal element; the limit argument
with `Dᵐ` replaces the structure theory of Iwasawa decompositions.
