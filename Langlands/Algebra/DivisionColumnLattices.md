# Lattices of column vectors over a local division algebra

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K`, with valuation ring `𝒪 = lattice K D 0`, maximal ideal `𝔭 = lattice K D 1`, the
uniformizer `ϖ = uniformizer K D` of `Langlands.Algebra.LocalDivisionUniformizer`, and residue
field `k_D`. On the space `D^m = Fin m → D` of column vectors, matrices act on the left and `D`
acts on the right. This module sets up the standard lattices of `D^m` and proves that a finite
chain of right `𝒪`-stable subgroups between `Λ_m = Λ_0 ϖ` and `Λ_0 = 𝒪^m` is contained in the
standard chain `Λ_0 ⊇ Λ_1 ⊇ ⋯ ⊇ Λ_m` after a change of basis by an element of `GL_m(𝒪)`.

For `m > 0`, the standard lattices `Λ_s`, `s ∈ ℤ`, form a strictly decreasing lattice chain of
period `m`: `Λ_{s+m} = Λ_s ϖ`, and consecutive members differ in exactly one coordinate. (For
`m = 0` the space `D^0` is zero and all `Λ_s` coincide.)

## Statements

All declarations are in the namespace `Langlands.CentralDivision`. Indices `a : Fin m` are
read as `0, …, m - 1`.

**Hermite's identity.**

- `stdExp m s a = ⌊(s + a)/m⌋` (integer division of `s + a` by `m`), with
  `stdExp_mono`, `stdExp_add_mul : stdExp m (s + m k) a = stdExp m s a + k`, `stdExp_zero`,
  `stdExp_mul : stdExp m (m k) a = k`, `stdExp_self`, `stdExp_eq_zero`, `stdExp_eq_one`.
- `sum_stdExp`: for `0 < m` and `s : ℤ`, `∑_{a < m} ⌊(s + a)/m⌋ = s`.

**Standard lattices and actions on subgroups.**

- `stdLattice K D m s = Λ_s`: the vectors `v` with `v a ∈ lattice K D ⌊(s + a)/m⌋` for every
  `a`; `mem_stdLattice`, `mem_stdLattice_mul` (`Λ_{mk} = (𝔭^k)^m`), `stdLattice_antitone`.
- `IsRightIntegral K D m L`: `L` is stable under right multiplication by every `c ∈ 𝒪`;
  `isRightIntegral_stdLattice`.
- `latMap m g L = g L` (image under `v ↦ g *ᵥ v`) and `rmulLat m L c = L c` (image under
  `v ↦ v c`), with `latMap_mul`, `latMap_one`, `latMap_mono`, `latMap_inv_latMap`,
  `latMap_latMap_inv` (for a unit `g`), `isRightIntegral_latMap`, `latMap_rmulLat`
  (`g (L c) = (g L) c`), `mem_latMap`, `mem_rmulLat`.
- `rmulLat_stdLattice`: `Λ_s ϖ^k = Λ_{s + m k}` for `s k : ℤ`.
- `stdDiag K D m s = δ_s`: the invertible diagonal matrix `diag(ϖ^⌊(s + a)/m⌋)`, and
  `latMap_stdDiag : δ_s Λ_0 = Λ_s`.

**Residue spaces.** The residue field `k_D` is commutative (`localDivisionResidueField`).

- `residueSpace K D m M hM`: for a right integral `M`, the `k_D`-subspace of `k_D^m` formed by
  the reductions of the vectors of `M` with entries in `𝒪`; `mem_residueSpace`,
  `residueSpace_mono`.
- `mem_of_residue_mem`: if `M` is right integral and `Λ_m ≤ M`, an integral vector whose
  reduction lies in the residue space of `M` lies in `M`.
- `mem_residueSpace_stdLattice`, `residueSpace_stdLattice`: for `k ≤ m`, the residue space of
  `Λ_{m-k}` is the `k`-th flag `(Pi.basisFun k_D (Fin m)).flag k`, the span of the first `k`
  standard basis vectors.
- `map_val_mulVec`, `map_residueMap_mulVec`: a matrix over `𝒪` acts on integral vectors
  compatibly with the inclusion into `D^m` and with the reduction to `k_D^m`.
- `eq_latMap_of_residueSpace_eq`: let `M`, `N` be right integral with `Λ_m ≤ M, N ≤ Λ_0`, and
  `x` a unit of `Matrix (Fin m) (Fin m) 𝒪` whose reduction maps the residue space of `N` onto
  that of `M`. Then `M = x N`.
- `exists_integral_flag_of_isChain`: for a finite set `𝓜` of right integral subgroups `M` with
  `Λ_m ≤ M ≤ Λ_0` that is a chain for inclusion, there is a unit `x` of
  `Matrix (Fin m) (Fin m) D` with `x Λ_0 = Λ_0` such that every `M ∈ 𝓜` equals `x Λ_s` for some
  natural number `s ≤ m`.

## Proof

`sum_stdExp`: with `f s i = ⌊(s + i)/m⌋`, shifting the index gives
`f (s + 1) i = f s (i + 1)`, and `f s m = f s 0 + 1`, so the sum increases by exactly `1` when
`s` increases by `1`. For `s = 0` every term `⌊i/m⌋` with `i < m` is `0`; induction on `s` in
both directions finishes.

`rmulLat_stdLattice` and `latMap_stdDiag` follow from `stdExp_add_mul` and from the fact that
multiplying by `ϖ^k` on either side shifts the lattices of `D` by `k`
(`mul_uniformizer_zpow_mem_lattice_iff`, `uniformizer_zpow_mul_mem_lattice_iff`); the inverse
images are given by multiplication by `ϖ^{-k}`.

`mem_of_residue_mem`: if `v` and some `v' ∈ M` have the same reduction, each entry of `v - v'`
has valuation `< 1`, i.e. lies in `𝔭`, so `v - v' ∈ Λ_m ≤ M`.

`residueSpace_stdLattice`: for `k ≤ m`, `⌊(m - k + a)/m⌋` is `0` for `a < k` and `1` for
`a ≥ k`, so the integral vectors of `Λ_{m-k}` are those whose entries of index `≥ k` lie in
`𝔭`, and their reductions are the vectors supported on the first `k` coordinates.

`eq_latMap_of_residueSpace_eq`: every vector of `Λ_0` has integral entries. For `u ∈ M`, the
reduction of `u` lies in the image of the residue space of `N`, so the reduction of `x⁻¹ u`
lies in the residue space of `N` and `x⁻¹ u ∈ N` by `mem_of_residue_mem`; hence `u ∈ x N`.
Conversely, for `v ∈ N` the reduction of `x v` lies in the residue space of `M`, so `x v ∈ M`.

`exists_integral_flag_of_isChain`: the residue spaces of the members of `𝓜` form a finite
chain of subspaces of `k_D^m` (`residueSpace_mono`). By `exists_basis_flag_of_isChain`
(`Langlands.Algebra.FlagBasis`) there is a basis `b` of `k_D^m` such that each of them is a
flag `b.flag k`. Let `X` be the matrix of the linear automorphism of `k_D^m` sending the
standard basis to `b`. Lift the entries of `X` to `𝒪` by a section of the reduction; the lifted
matrix has invertible reduction `X`, so it is a unit `x` of `Matrix (Fin m) (Fin m) 𝒪`
(`isUnit_of_isUnit_map_residueMap`, `Langlands.Algebra.DivisionMatrixReduction`). The
reduction of `x` maps the `k`-th standard flag, the residue space of `Λ_{m-k}`, onto
`b.flag k` (`Basis.flag_map`). Hence `eq_latMap_of_residueSpace_eq` gives `M = x Λ_{m-k}` for a
member `M` with residue space `b.flag k`, and `Λ_0 = x Λ_0` from the full flag `k = m`.
