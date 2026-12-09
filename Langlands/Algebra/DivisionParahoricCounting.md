# Measures of the sets of conjugators into a parahoric order

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` carrying its module topology, `m > 0`, and `Y` an `m × m` matrix over `D`. Write
`𝔄_t = parahoricOrder K D m t` and `P_t = parahoricUnits K D m t` for the parahoric order and
parahoric subgroup of a finite set `t` of integers, `deg = matDeg K D m` for the degree on
`GL_m(D)`, `idx = latIdx K D m` for the index of a lattice in `D^m`, and
`stableChains K D m Y j t` for the cyclic chains of `Y`-stable lattices of type `t` and degree
`j` (`Langlands.Algebra.DivisionStableLatticeChains`).

The results are stated for a topological group `G` with a continuous group isomorphism
`φ : G ≃* GL_m(D)`, so that they apply to the unit group of a central simple algebra `B` through
an isomorphism `B ≅ M_m(D)`. For a nonempty type `t ⊆ [0, m)` and an integer `j`, the set

`X_{t,j} = {g ∈ G : φ(g)⁻¹ Y φ(g) ∈ 𝔄_t, deg φ(g) = j}`

is the disjoint union of the cosets `g φ⁻¹(P_t)` in `G` attached to the chains in
`stableChains K D m Y j t` (`Langlands.Algebra.DivisionParahoricCosets`). If `X_{t,j}` is
compact, the number of chains is finite, and whenever the number of chains is finite, the
measure of `X_{t,j}` under a left-invariant measure is the number of chains times the volume of
`φ⁻¹(P_t)`. Both conditions are needed. For `K = D = ℚ_p`, `m = 1`, `φ` the identity, `Y = 0`,
`j = 0` and `t = {0, 2}` (not contained in `[0, m)`), the set `X_{t,0} = ℤ_pˣ` has positive
measure while no chain of type `t` exists. For `m = 2`, `t = {0}`, `Y = 0` and `j = 0`, the
lattices `p^k ℤ_p ⊕ p^{-k} ℤ_p` give infinitely many chains, so `X_{t,0}` has infinite measure
while `Set.ncard` of the infinite chain family is `0`.

## Statements

The declarations are in the namespace `Langlands.CentralDivision`.

- `finite_image_of_isLocallyConstant`: a locally constant map takes finitely many values on a
  compact set.
- `preimage_smul_set_mulEquiv`: for a group isomorphism `φ`, `φ⁻¹(a S) = φ⁻¹(a) φ⁻¹(S)`.
- `isLocallyConstant_of_mul_right_invariant`: a map on a topological group with continuous
  multiplication that is invariant under right multiplication by the elements of an open set
  `U ∋ 1` is locally constant.
- `latticeChainOf_mul_of_mem`: `{g p Λ_s : s ∈ t} = {g Λ_s : s ∈ t}` for `p ∈ P_t`.
- `isLocallyConstant_latticeChainOf_comp`, `isLocallyConstant_matDeg_comp`: the maps
  `g ↦ {φ(g) Λ_s : s ∈ t}` and `g ↦ deg φ(g)` are locally constant on `G` (the latter uses
  `deg = 0` on the open subgroup `P_{0}`).
- `finite_stableChains`: for `t` nonempty, if `X_{t,j}` is compact then
  `stableChains K D m Y j t` is finite.
- `measure_setOf_conj_mem_parahoricOrder`: for a left-invariant measure `μ` on `G` (with
  open sets measurable), `t ⊆ [0, m)` nonempty, and `stableChains K D m Y j t` finite,
  `μ(X_{t,j}) = #stableChains K D m Y j t · μ(φ⁻¹(P_t))`.
- `finite_setOf_stableLattice`: if the set of `g` with `φ(g)⁻¹ Y φ(g) ∈ 𝔄_{0}` and
  `deg φ(g) ∈ [a, b]` is compact, then the `Y`-stable lattices `L` with `a ≤ idx L ≤ b` are
  finite in number.

## Proofs

`finite_image_of_isLocallyConstant` gives the target the discrete topology, under which a
locally constant map is continuous, so the image of a compact set is compact and discrete,
hence finite. `isLocallyConstant_of_mul_right_invariant` uses the open neighbourhood `x U` of
`x`. The maps `g ↦ {φ(g) Λ_s : s ∈ t}`, `g ↦ deg φ(g)` and `g ↦ φ(g) Λ_0` are invariant under
right multiplication by `φ⁻¹(P_t)`, respectively `φ⁻¹(P_{0})`, which are open because `P_t` is
open (`isOpen_parahoricUnits`) and `φ` is continuous.

`finite_stableChains`: every chain in `stableChains K D m Y j t` is `{g Λ_s : s ∈ t}` for some
`g` of degree `j` with `g⁻¹ Y g ∈ 𝔄_t` (`exists_latticeChainOf_eq`), so it is a value of the
locally constant map `g ↦ {φ(g) Λ_s : s ∈ t}` on the compact set `X_{t,j}`.

`measure_setOf_conj_mem_parahoricOrder` applies `measure_eq_ncard_mul_of_fibres` of
`Langlands.HarmonicAnalysis.UnitConjugation.DegreeWindowUnfolding` to the map
`g ↦ {φ(g) Λ_s : s ∈ t}`: it sends `X_{t,j}` into `stableChains K D m Y j t`
(`latticeChainOf_mem_stableChains`), and its fibre over a chain is the preimage under `φ` of a
coset `g₀ P_t` (`setOf_latticeChainOf_eq`), that is the coset `φ⁻¹(g₀) φ⁻¹(P_t)`.

`finite_setOf_stableLattice`: every lattice is `g Λ_0` for a unit `g`
(`exists_eq_latMap_stdLattice_zero`), with `idx (g Λ_0) = deg g`; if it is `Y`-stable, then
`g⁻¹ Y g ∈ 𝔄_{0}`. So the lattices in question are values of the locally constant map
`g ↦ φ(g) Λ_0` on the given compact set.
