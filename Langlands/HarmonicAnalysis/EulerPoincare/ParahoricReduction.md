# Reduction of parahoric subgroups of `GL_m(D)`

Let `D` be a central division algebra over a nonarchimedean local field `K`, with integers
`𝒪_D`, maximal ideal `𝔭_D` and residue field `k_D`. Reduction modulo `𝔭_D` maps `M_m(𝒪_D)`
onto `M_m(k_D)`, and the standard facts of the theory of parahoric subgroups follow: an integral
matrix with invertible reduction is a unit of `M_m(𝒪_D)`, and the parahoric subgroup `P_t`
attached to a set `t` of indices with `0 ∈ t ⊆ {0, …, m-1}` is the preimage of a group of
block-triangular invertible matrices over `k_D`. This module proves these facts for the
parahoric orders `𝔄_t` and subgroups `P_t` of `Langlands.Algebra.DivisionParahoric`, with
reduction `matResidue K D m 0` (entrywise residue `resD`) of
`Langlands.HarmonicAnalysis.EulerPoincare.MatrixLatticeVolume`.

## Statements

All declarations are in the namespace `Langlands.HarmonicAnalysis.EulerPoincare`. Here
`M_m(𝔭_D^j)` is `matLattice K D m j` and `lattice K D j` is `𝔭_D^j ⊆ D`.

### Residues

- `resD_coe`, `resD_zero`, `resD_one`: on `𝒪_D` the residue `resD` is the residue map, and it
  sends `0` and `1` to `0` and `1`.
- `resD_eq_zero_iff`: an element of `𝒪_D` has residue `0` iff it lies in `𝔭_D`.
- `one_mem_lattice_zero`: `1 ∈ 𝒪_D`.
- `resD_sum_mul`: for families `f, g` in `𝒪_D`, the residue of `∑ f i g i` is
  `∑ resD(f i) resD(g i)`.
- `matResidue_zero_apply`: the reduction of `X` at `(a, b)` is `resD (X a b)`.
- `mul_mem_matLattice`: `M_m(𝔭_D^i) · M_m(𝔭_D^j) ⊆ M_m(𝔭_D^{i+j})`;
  `one_mem_matLattice_zero` and `pow_mem_matLattice_zero`: `M_m(𝒪_D)` contains `1` and is
  closed under powers.
- `matResidue_zero_mul`, `matResidue_zero_one`, `matResidue_zero_pow`: on `M_m(𝒪_D)` the
  reduction is multiplicative, sends `1` to `1` and commutes with powers.
- `vecMul_mem_lattice`: if all entries of the row vector `v` lie in `𝔭_D^i` and
  `X ∈ M_m(𝔭_D^j)`, all entries of `v X` lie in `𝔭_D^{i+j}`.
- `resD_vecMul`: for `v` integral and `X ∈ M_m(𝒪_D)`, the residue of `v X` is
  `resD(v) · X̄`.

### Integral matrices with invertible reduction

Let `X ∈ M_m(𝒪_D)` have invertible reduction `X̄`.

- `mem_lattice_one_of_vecMul`: if the row vector `v` is integral and all entries of `v X` lie in
  `𝔭_D`, then all entries of `v` lie in `𝔭_D`. Below, `(𝔭_D^k)^m` denotes the row vectors with
  all entries in `𝔭_D^k`.
- `mem_lattice_succ_of_vecMul`: if `v ∈ (𝔭_D^k)^m` and `v X ∈ (𝔭_D^{k+1})^m`, then
  `v ∈ (𝔭_D^{k+1})^m`.
- `mem_lattice_of_vecMul`: if `k ≤ j`, `v ∈ (𝔭_D^k)^m` and `v X ∈ (𝔭_D^j)^m`, then
  `v ∈ (𝔭_D^j)^m`.
- `exists_forall_mem_lattice`: every `v ∈ D^m` lies in `(𝔭_D^k)^m` for some `k`.
- `eq_zero_of_forall_mem_lattice`: an element of every `𝔭_D^j` is `0`.
- `exists_unit_of_isUnit_matResidue`: `X` is a unit of `M_m(D)` and `X⁻¹ ∈ M_m(𝒪_D)`.

### Parahoric subgroups

Let `t` be a finite set of integers with `0 ≤ s < m` for all `s ∈ t`.

- `stdExp_eq_ite`: for `0 ≤ s < m` the exponent `stdExp m s a` of the `a`-th coordinate of the
  standard lattice `Λ_s` is `0` if `s + a < m` and `1` otherwise.
- `mem_parahoricOrder_of_mem_matLattice_one`: `M_m(𝔭_D) ⊆ 𝔄_t`.
- `mem_parahoricOrder_iff_matResidue` (for `0 ∈ t`): `X ∈ 𝔄_t` iff `X ∈ M_m(𝒪_D)` and
  `X̄ a b = 0` whenever `b + s < m ≤ a + s` for some `s ∈ t`.
- `residuePattern K D m t` (defined for every finite set `t` of integers): the set of
  invertible `M ∈ M_m(k_D)` with `M a b = 0` whenever `b + s < m ≤ a + s` for some `s ∈ t`. Only
  for `0 ∈ t ⊆ {0, …, m-1}` is it identified with the reduction of `P_t`, by the next statement;
  for `K = D = ℚ_p`, `m = 2` and `t = {0, 3}` the inequalities are vacuous, so it contains the swap matrix,
  while `P_{0,3} = P_{0,1}` reduces into the upper triangular matrices.
- `exists_mem_parahoricUnits_iff` (for `0 ∈ t`): a matrix `X` is the value of an element of
  `P_t` iff `X ∈ M_m(𝒪_D)` and `X̄ ∈ residuePattern K D m t`.

## Proofs

The residue lemmas lift the integral entries to the subring `𝒪_D`, where `resD` is the ring
homomorphism `residueMap`; multiplicativity of the reduction on `M_m(𝒪_D)` is then entrywise
from `resD_sum_mul`.

For `mem_lattice_one_of_vecMul`, reducing `v X ≡ 0` gives `resD(v) X̄ = 0`, so `resD(v) = 0`
because right multiplication by the unit `X̄` is injective (`vecMul_injective_of_isUnit`).
`mem_lattice_succ_of_vecMul` applies this to `ϖ^{-k} v`, where `ϖ` is the uniformizer of `D`,
using that left multiplication by `ϖ^{-k}` maps `𝔭_D^{k+i}` onto `𝔭_D^i`
(`uniformizer_zpow_neg_mul_mem_lattice_iff`); `mem_lattice_of_vecMul` iterates it from `k` up to
`j` by induction on `j - k`. `exists_forall_mem_lattice` takes `k` below the orders of the
nonzero coordinates (`Finite.exists_ge`).

In `exists_unit_of_isUnit_matResidue`, if `v X = 0` then `v ∈ (𝔭_D^j)^m` for every large `j`,
so `v = 0`: right multiplication by `X` on row vectors is injective, that is, `X` is right
regular (`isRightRegular_iff_vecMul_injective`). As `M_m(D)` is finite-dimensional over `K`, it
is an Artinian ring (`IsArtinianRing.of_finite`), in which right regular elements are units
(`IsArtinianRing.isUnit_iff_isRightRegular`). For the inverse, the row `y` of `X⁻¹` with index
`a` satisfies `y X = e_a ∈ 𝒪_D^m` and lies in some `(𝔭_D^k)^m`; `mem_lattice_of_vecMul` from
`min k 0` up to `0` gives `y ∈ 𝒪_D^m`.

For `0 ≤ s < m`, the entry condition `X a b ∈ 𝔭_D^{stdExp s a - stdExp s b}` of
`mem_parahoricOrder_iff_entries` asks `X a b ∈ 𝔭_D` when `b + s < m ≤ a + s`, and otherwise
asks at most `X a b ∈ 𝒪_D` (the exponent is `0` or `-1`); for `s = 0` it is `X ∈ M_m(𝒪_D)`.
This gives `mem_parahoricOrder_of_mem_matLattice_one` and, with `resD_eq_zero_iff`,
`mem_parahoricOrder_iff_matResidue`.

In `exists_mem_parahoricUnits_iff`, an element `g ∈ P_t` has `g, g⁻¹ ∈ 𝔄_t ⊆ M_m(𝒪_D)`
(`mem_parahoricUnits_iff`), so the reductions of `g` and `g⁻¹` are mutually inverse and the
pattern comes from `mem_parahoricOrder_iff_matResidue`. Conversely, if `X ∈ M_m(𝒪_D)` has
reduction in `residuePattern t`, then `X = g` is a unit with `g⁻¹ ∈ M_m(𝒪_D)`
(`exists_unit_of_isUnit_matResidue`) and `g ∈ 𝔄_t`. The reduction of `g` lies in the finite
group `GL_m(k_D)`, so it has some finite order `N ≥ 1`, and `Z = g^N - 1 ∈ M_m(𝔭_D)`
(`matResidue_eq_iff`). Then `g⁻¹ = g^{N-1} - g⁻¹ Z` with `g^{N-1} ∈ 𝔄_t` and
`g⁻¹ Z ∈ M_m(𝔭_D) ⊆ 𝔄_t`, so `g⁻¹ ∈ 𝔄_t` and `g ∈ P_t`.
