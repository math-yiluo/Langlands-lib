# Cosets of parahoric subgroups and chains of stable lattices

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` with uniformizer `ϖ`, `m` a natural number, and `Y` an `m × m` matrix over `D`. Write
`Λ_s = stdLattice K D m s` for the standard lattices in `D^m`, `𝔄_t = parahoricOrder K D m t`
for the parahoric order of a finite set `t` of integers (the matrices `X` with `X Λ_s ⊆ Λ_s` for
every `s ∈ t`), `P_t = parahoricUnits K D m t` for the corresponding parahoric subgroup of
`GL_m(D)` (the units `g` with `g Λ_s = Λ_s` for every `s ∈ t`), `deg = matDeg K D m` for the
degree on `GL_m(D)` and `idx = latIdx K D m` for the index of a lattice (so
`idx (g Λ_s) = deg g + s` when `m > 0`). Matrices act on the left of `D^m`; `latMap m X L` is the
image `X L`.

The module `Langlands.Algebra.DivisionStableLatticeChains` defines
`stableChains K D m Y j t`: the finite sets `𝓛` of lattices `L` with `Y L ⊆ L` whose shifted
indices `idx L - j` form exactly the set `t`, any two of which satisfy
`L' ⊆ L` and `L ϖ ⊆ L'` whenever `idx L ≤ idx L'`. This module identifies, for `t ⊆ [0, m)`
nonempty, the elements `g ∈ GL_m(D)` of degree `j` with `g⁻¹ Y g ∈ 𝔄_t` sharing one chain
`{g Λ_s : s ∈ t}` with one left coset `g₀ P_t`. This is the lattice-chain description of
parahoric subgroups of `GL_m(D)` (Bruhat–Tits): `GL_m(D)` acts on the chains of lattices, the
stabilizer of the standard chain `{Λ_s : s ∈ t}` is `P_t`, and the orbit of the standard chain of
type `t` under the elements of degree `j` consists of all chains of type `t` with indices
`j + t`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

- `latMap_inv_le_iff`: for a unit `g`, `g⁻¹ M ⊆ L` if and only if `M ⊆ g L`.
- `conj_mem_parahoricOrder_iff`: `g⁻¹ Y g ∈ 𝔄_t` if and only if every lattice `g Λ_s`, `s ∈ t`,
  is `Y`-stable: `Y (g Λ_s) ⊆ g Λ_s`.
- `latticeChainOf K D m t g`: the finite set of lattices `{g Λ_s : s ∈ t}`.
- `latMap_stdLattice_rmulLat`: `(g Λ_s) ϖ = g Λ_{s+m}`.
- `latticeChainOf_mem_stableChains`: for `m > 0`, `t ⊆ [0, m)` and `g⁻¹ Y g ∈ 𝔄_t`, the set
  `{g Λ_s : s ∈ t}` belongs to `stableChains K D m Y (deg g) t`.
- `exists_latticeChainOf_eq`: for `m > 0`, `t` nonempty and `𝓛 ∈ stableChains K D m Y j t`,
  there is a unit `g` with `g⁻¹ Y g ∈ 𝔄_t`, `deg g = j` and `{g Λ_s : s ∈ t} = 𝓛`.
- `matDeg_eq_zero_of_mem_parahoricUnits`: for `m > 0` and `t` nonempty, every element of `P_t` has
  degree `0`.
- `setOf_latticeChainOf_eq`: for `m > 0`, `t` nonempty and `𝓛 ∈ stableChains K D m Y j t`, the
  set of units `g` with `g⁻¹ Y g ∈ 𝔄_t`, `deg g = j` and `{g Λ_s : s ∈ t} = 𝓛` is a left coset
  `g₀ P_t`.

## Proofs

`latMap_inv_le_iff` applies the monotone map `latMap g` (respectively `latMap g⁻¹`) and cancels
`g g⁻¹`. `conj_mem_parahoricOrder_iff` unfolds `g⁻¹ Y g Λ_s ⊆ Λ_s` with `latMap_mul` and applies
`latMap_inv_le_iff`. `latMap_stdLattice_rmulLat` moves right multiplication by `ϖ` past `g`
and uses `Λ_s ϖ = Λ_{s+m}`.

For `latticeChainOf_mem_stableChains`: each `g Λ_s` is a lattice and is `Y`-stable by
`conj_mem_parahoricOrder_iff`; its index is `deg g + s`, so the shifted indices form `t`; and for
`s, s' ∈ t ⊆ [0, m)` with `s ≤ s'`, the inclusions `Λ_{s'} ⊆ Λ_s` and
`Λ_s ϖ = Λ_{s+m} ⊆ Λ_{s'}` (antitonicity of the standard chain) are carried over by `g`.

For `exists_latticeChainOf_eq`: let `s₀ = min t` and let `L₀ ∈ 𝓛` be the member with
`idx L₀ - j = s₀`, which has the smallest index. Every member `L` of `𝓛` lies between `L₀ ϖ`
and `L₀`, and any two members are comparable, so the adapted basis theorem for chains of lattices
(`exists_latMap_stdLattice_of_isChain` of `Langlands.Algebra.DivisionLatticeChains`) gives a unit
`g₁` with `g₁ Λ_0 = L₀` such that every member of `𝓛` is some `g₁ Λ_{s'}`. Comparing indices,
`deg g₁ = j + s₀`. Then `g = g₁ Π^{-s₀}`, with `Π` the shift of
`Langlands.Algebra.DivisionLatticeIndex`, satisfies `g Λ_s = g₁ Λ_{s - s₀}`, has degree `j`, and
every member `L` of `𝓛` equals `g Λ_{idx L - j}`; hence `{g Λ_s : s ∈ t} = 𝓛`, and
`g⁻¹ Y g ∈ 𝔄_t` because the members of `𝓛` are `Y`-stable.

`matDeg_eq_zero_of_mem_parahoricUnits` compares `idx (p Λ_s) = deg p + s` with
`idx Λ_s = s` for some `s ∈ t`. For `setOf_latticeChainOf_eq`, take `g₀` from
`exists_latticeChainOf_eq`. If `g` is in the set, then for `s ∈ t` the lattice `g Λ_s` belongs to
`{g₀ Λ_{s'} : s' ∈ t}`; equal indices and equal degrees force `s' = s`, so `g Λ_s = g₀ Λ_s` and
`g₀⁻¹ g ∈ P_t`. Conversely, for `p ∈ P_t` the unit `g₀ p` has `g₀ p Λ_s = g₀ Λ_s` for every
`s ∈ t`, degree `deg g₀ + deg p = j`, and the same chain.
