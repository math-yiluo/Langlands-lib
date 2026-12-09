# Stable lattices of integral matrices

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K`, with valuation ring `𝒪_D` and lattices `𝔭^j = lattice K D j`. For `m > 0` let
`Λ_0 = stdLattice K D m 0 = 𝒪_D^m` be the standard lattice of the right `D`-module
`D^m = Fin m → D` (`Langlands.Algebra.DivisionColumnLattices`); matrices act on the left, and
`latMap m X L` is the image `X L`. A lattice (`IsLattice K D m L`, from
`Langlands.Algebra.DivisionLatticeChains`) is an additive subgroup `L` that is stable under right
multiplication by `𝒪_D` (`IsRightIntegral`) and satisfies `Λ_{mk} ⊆ L ⊆ Λ_{-mk}` for some
natural number `k`, where `Λ_s = stdLattice K D m s`.

This module proves the familiar fact that an integral element stabilizes a lattice: if `Y ∈ M_m(D)`
is a root of a monic polynomial `p` with coefficients in `𝒪_K`, then `Y L ⊆ L` for the lattice
`L = ∑_{k < N} Y^k Λ_0`, where `N` is the degree of `p`. This is the matrix version of the
statement that a finitely generated `𝒪_K`-module `𝒪_K[Y] Λ_0` is a lattice stable under `Y`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

- `smul_eq_rmulHom`: for `a ∈ K` and a column vector `v`, the scalar multiple `a • v` is the
  right multiplication of `v` by `a ∈ D` (`rmulHom m (algebraMap K D a) v`).
- `exists_isLattice_latMap_le`: let `m > 0`, `Y ∈ M_m(D)`, and `p ∈ K[X]` monic with
  `v(p_i) ≤ 1` for every coefficient `p_i` (`valuation K (p.coeff i) ≤ 1`). If `p(Y) = 0`
  (`Polynomial.aeval Y p = 0`), then there is a lattice `L` of `D^m` with `Y L ⊆ L`.

## Proofs

`smul_eq_rmulHom` is coordinatewise: `a • x = (algebraMap K D a) x = x (algebraMap K D a)`, since
the image of `K` is central in `D` (`Algebra.commutes`).

For `exists_isLattice_latMap_le`, let `N = deg p` and `L = ⨆_{k < N} Y^k Λ_0`, a finite supremum
of additive subgroups. Since `p` is monic and `p(Y) = 0`, `p` is not the constant `1`, so
`N > 0` and `Λ_0 = Y^0 Λ_0 ⊆ L`. Each `Y^k Λ_0` is right integral (`isRightIntegral_latMap`,
`isRightIntegral_stdLattice`), and so is a supremum of right integral subgroups
(`isRightIntegral_sup`; the empty supremum `⊥` is right integral trivially). For the upper bound,
`exists_entries_mem_lattice` gives for each `k` an integer `c_k` with all entries of `Y^k` in
`𝔭^{-c_k}`; with `c = max_{k < N} c_k`, `latMap_stdLattice_mul_le` gives
`Y^k Λ_0 ⊆ Λ_{-m c_k} ⊆ Λ_{-m c}`, so `L ⊆ Λ_{-mc}`. Together with
`Λ_{mc} ⊆ Λ_0 ⊆ L` this shows that `L` is a lattice.

For stability it suffices to show `Y (Y^k Λ_0) = Y^{k+1} Λ_0 ⊆ L` for each `k < N`
(`latMap_mul`). For `k + 1 < N` this is one of the summands. For `k + 1 = N`, the relation
`p(Y) = 0` with leading coefficient `1` gives `Y^N = -∑_{i < N} p_i Y^i`
(`Polynomial.aeval_eq_sum_range`). For `v ∈ Λ_0`,
`Y^N v = ∑_{i < N} Y^i ((-p_i) • v)`, and `(-p_i) • v` is the right multiple of `v` by the
element `-p_i ∈ 𝒪_D` (`smul_eq_rmulHom`; `algebraMap_mem_lattice_zero_iff` with `v(-p_i) ≤ 1`),
which lies in `Λ_0` because `Λ_0` is right integral. Hence each summand lies in `Y^i Λ_0 ⊆ L`,
and so does the sum.
