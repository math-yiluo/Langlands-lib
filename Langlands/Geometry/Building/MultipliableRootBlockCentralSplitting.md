# Root blocks of multipliable roots: the group side

Lean module: `Langlands.Geometry.Building.MultipliableRootBlockCentralSplitting`.

Let `a` be a relative root with `2a` a relative root, `x` a point of the apartment, and
`0 < r ≤ s ≤ 2r`. Two elements of `U_{a,x,r}` with the same image in `U_a(F)/U_{2a}(F)` differ
by an element of `U_{a,x,r} ∩ U_{2a}(F)`. By axiom V 4 this is `U_{2a,x,2r}`, which lies in
`U_{2a,x,s}`. So the ambiguity in writing an element of the root block `U_{a,x,r}U_{2a,x,r}` as a
product `u w` with `u ∈ U_{a,x,r}` and `w ∈ U_{2a,x,r}` disappears modulo the block at depth `s`.
Under the apartment axioms, this module turns this into the Moy–Prasad isomorphism of the root
block, the root-block component of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1 (1). The input is a pair of coordinates `θV`, `θW` on `U_a(F)` and `U_{2a}(F)`
with the properties listed below (additivity, kernel, injectivity, disjoint values) whose
images of the filtration subgroups are the Lie lattices.
The formulation and proofs are internal to the Library.

## Contents

- `HasMoyPrasadQuotientIsoOnProducts` asks for a surjective homomorphism from the
  depth-`r` subgroup to the additive lattice quotient, written multiplicatively, with kernel
  the depth-`s` subgroup restricted to the domain. Its representative equation gives the
  value on each factorization `a b` whenever the sum of its two coordinates lies in the
  numerator lattice.
- `hasMoyPrasadQuotientIsoOnProducts_of_centralProduct` proves this formula by an abstract
  group-theoretic criterion. The data
  are subgroups `W ≤ U` of a group with `W` commuting with `U`, and `H₁ = A₁B₁ ⊇ H₂ = A₂B₂` with
  `A₂ ≤ A₁ ≤ U` and `B₂ ≤ B₁ ≤ W`. Let `θV` be additive on `U` with kernel `W` there, `θW`
  additive and injective on `W`, and `θV(U) ∩ θW(W) = 0` (in the form `hdisj`). If
  `A₁ ∩ W ⊆ B₂` and `gᵢ = θV(Aᵢ) + θW(Bᵢ)`, the criterion gives
  `HasMoyPrasadQuotientIsoOnProducts`. The map
  `a b ↦ θV(a) + θW(b) mod g₂` is well defined: if `a b = a' b'`, then `a'⁻¹ a ∈ A₁ ∩ W ⊆ B₂`,
  and the difference of the two values lies in `θW(B₂)`. It is a surjective homomorphism, by
  centrality of `W` and additivity. Its kernel is `H₂`. Suppose `θV(a₀) + θW(b₀) = θV(a) + θW(b)`
  with `a ∈ A₂`, `b ∈ B₂`. Then `θV(a⁻¹a₀) + θW(b⁻¹b₀) = 0`. Disjointness and injectivity give
  `b₀ = b` and `θV(a⁻¹a₀) = 0`, so `a⁻¹a₀ ∈ A₁ ∩ W ⊆ B₂`. Hence
  `a₀b₀ = a · (a⁻¹a₀ b₀) ∈ A₂B₂`.
- `hasMoyPrasadQuotientIso_of_centralProduct` uses the homomorphism, surjectivity and kernel
  from the criterion to give `HasMoyPrasadQuotientIso`.
- `ParahoricBuildingData.rootGroupPoints_two_nsmul_le`: `U_{2a}(F) ⊆ U_a(F)`.
- `ParahoricBuildingData.mem_filtration_two_nsmul_iff`: for `g ∈ U_{2a}(F)`,
  `g ∈ U_{a,x,r} ↔ g ∈ U_{2a,x,2r}`. This is axiom V 4 (`IsRootDatumValuation.double`,
  `x_{2a}(g) = 2 x_a(g)`).
- `ParahoricBuildingData.multipliableRootBlock_hasMoyPrasadQuotientIso hP L x α h2a θV θW ...`:
  for a `LieFiltrationData` `L` and coordinates `θV`, `θW : G(F) → Lie(G)` as in the criterion
  (on `U_a(F)` and `U_{2a}(F)`), assume that for every `t > 0` the lattice
  `rootBlockLie x α t = u_{a,x,t} + u_{2a,x,t}` of `L` is `θV(U_{a,x,t}) + θW(U_{2a,x,t})`
  (`hlie`). Then for `0 < r ≤ s ≤ 2r` the root block quotient is isomorphic to the quotient of
  these lattices, in the form of `MultipliableRootBlockIsomorphismStatement`. The blocks are
  subgroups under the apartment axioms (`filtrationBlockSubgroup`, module
  `MoyPrasadBlockExchange`). `U_{2a}(F)` commutes with `U_a(F)`
  (`doubleRootGroupPoints_commute`). The criterion applies with `A₁ ∩ W ⊆ U_{2a,x,2r} ⊆ B₂`.
