# Parahoric orders and parahoric subgroups of `GL_m(D)`

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K`, with the lattices `lattice K D j = 𝔭^j` of `Langlands.Algebra.LocalDivisionLattices`.
On `D^m = Fin m → D` matrices act on the left, and `Λ_s = stdLattice K D m s` (`s : ℤ`) are the
standard lattices of `Langlands.Algebra.DivisionColumnLattices`: `v ∈ Λ_s` when
`v a ∈ 𝔭^{e_s(a)}` for every coordinate `a`, with `e_s(a) = stdExp m s a = ⌊(s + a)/m⌋`.

For a finite set `t` of integers this module defines the parahoric order
`𝔄_t = {X | X Λ_s ⊆ Λ_s for all s ∈ t}` and the parahoric subgroup
`P_t = {g | g Λ_s = Λ_s for all s ∈ t}` of the unit group of `M_m(D)`, the subgroup fixing each
lattice `Λ_s`, `s ∈ t`. For every finite `t`, `𝔄_t` and `P_t` are open. For nonempty `t` they are
moreover compact: they are the orders and the compact open subgroups attached to the lattice
chains `(Λ_s)_{s ∈ t}`, as in the description of the parahoric subgroups of `GL_m(D)` by lattice
chains (Bruhat–Tits). For the empty set the conditions are vacuous: `𝔄_∅` is the whole matrix
algebra and `P_∅` the whole unit group; for `m > 0` these are not compact, and they are not
parahoric (for `m = 0` both are singletons). Only
nonempty `t ⊆ {0, …, m-1}` is of interest, since `Λ_{s+m} = Λ_s ϖ`, but the definitions allow
any finite set.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`; `latMap m X L` is the image
`X L` of the subgroup `L` under `v ↦ X v`.

- `latMap_le_stdLattice_iff`: `X Λ_s ⊆ Λ_s` if and only if every entry satisfies
  `X a b ∈ 𝔭^{e_s(a) - e_s(b)}`.
- `parahoricOrder K D m t`: the order `𝔄_t`, a subring of `Matrix (Fin m) (Fin m) D`;
  `mem_parahoricOrder` (definition) and `mem_parahoricOrder_iff_entries`
  (`X a b ∈ 𝔭^{e_s(a) - e_s(b)}` for all `s ∈ t` and all `a, b`).
- `parahoricUnits K D m t`: the subgroup `P_t`, the intersection over `s ∈ t` of the stabilizers
  `latStab D m Λ_s`; `mem_parahoricUnits` (`g Λ_s = Λ_s` for `s ∈ t`).
- `mem_parahoricUnits_iff`: a unit `g` lies in `P_t` if and only if `g` and `g⁻¹` lie in `𝔄_t`;
  `parahoricUnits_eq_preimage` restates this as an equality of sets.

For the topological statements `D` carries a topology with `IsModuleTopology K D`, and matrices
and units carry the product and unit-group topologies.

- `isCompact_setOf_entries`, `isOpen_setOf_entries`, `isClosed_setOf_entries`: for any integers
  `e a b`, the set of matrices with `X a b ∈ 𝔭^{e a b}` for all `a, b` is compact, open and
  closed.
- `parahoricOrder_eq_iInter`: `𝔄_t` as an intersection of such sets.
- `isOpen_parahoricOrder`, `isClosed_parahoricOrder`: `𝔄_t` is open and closed;
  `isCompact_parahoricOrder`: `𝔄_t` is compact when `t` is nonempty.
- `t2Space_of_isModuleTopology`: `D` is Hausdorff.
- `isOpen_parahoricUnits`: `P_t` is open in the unit group; `isCompact_parahoricUnits`: `P_t` is
  compact when `t` is nonempty.

## Proofs

For `latMap_le_stdLattice_iff`, the forward direction applies `X` to the vector with
`ϖ^{e_s(b)}` in coordinate `b` and zeros elsewhere, which lies in `Λ_s`; its image has
`a`-coordinate `X a b ϖ^{e_s(b)}`, which lies in `𝔭^{e_s(a)}` exactly when
`X a b ∈ 𝔭^{e_s(a) - e_s(b)}` (`mul_uniformizer_zpow_mem_lattice_iff`). The converse expands
`(X v) a = Σ_b X a b v b` and uses `𝔭^i 𝔭^j ⊆ 𝔭^{i+j}`. The entrywise description makes `𝔄_t`
closed under addition and negation; closure under multiplication and the identity come from
`latMap_mul` and `latMap_one`.

A unit `g` with `g Λ_s = Λ_s` maps `Λ_s` into itself, and so does `g⁻¹` since
`g⁻¹ Λ_s = g⁻¹ (g Λ_s) = Λ_s`. Conversely, if `g Λ_s ⊆ Λ_s` and `g⁻¹ Λ_s ⊆ Λ_s` then
`Λ_s = g (g⁻¹ Λ_s) ⊆ g Λ_s`.

The set of matrices with entries in prescribed lattices is the product, over the `m²` entries,
of the sets `𝔭^{e a b}`, which are compact, open and closed in `D`
(`isCompact_lattice`, `isOpen_lattice`, `isClosed_lattice`); finite products of such sets are
compact, open and closed. Hence `𝔄_t`, a finite intersection of such sets, is open and closed,
and for `s ∈ t` it is a closed subset of the compact set attached to `s`.

`D` is Hausdorff because the coordinate map of the basis `Module.finBasis K D` is an injective
linear map from `D` to the coordinate space `K^{[D:K]}`, which is continuous for the module
topology. In the unit group, `P_t` is the set of `g` with `g ∈ 𝔄_t`
and `g⁻¹ ∈ 𝔄_t`, the preimage of an open set under the continuous maps `g ↦ g` and `g ↦ g⁻¹`.
For compactness, `M_m(D)` is a Hausdorff topological ring, so the embedding
`g ↦ (g, op g⁻¹)` of the unit group into `M_m(D) × M_m(D)ᵐᵒᵖ` is a closed embedding
(`Units.isClosedEmbedding_embedProduct`), and `P_t` is the preimage of the compact set
`𝔄_t × op(𝔄_t)`.
