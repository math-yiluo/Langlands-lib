# Bounded conjugacy classes modulo the central torus

Module `Langlands.Stabilization.Geometric.UnramifiedClasses`.

## Setting

`G : GlobalKGroup F` is a global `K`-group over a number field `F`, with local `K`-groups
`G.localGroup v` at the places `v`. `Z : GlobalCentralTorus G` is a central induced torus. For a
finite set `W` of places and a tuple `j : G.Indices W` of local components, `G.ComponentPoints W j`
is the product over `v ∈ W` of the rational points of the component `j v` of `G.localGroup v`.
`Z.Points W` is the product of the local points of `Z`, and it maps to every
`G.ComponentPoints W j` by the central embedding `Z.embedAt W j`.

## Definitions

- `GlobalKGroup.componentPointTopology G W j` is the product topology on `G.ComponentPoints W j`.
  Each factor has the topology `Component.pointTopology` of the local field `F_v`.
- `GlobalCentralTorus.IsBoundedModulo Z W x` says that `x ∈ G.ComponentPoints W j` is bounded
  modulo `Z_W`. That is, some compact set `C ⊆ G_W` satisfies: for every `n ∈ ℤ` there is
  `z ∈ Z_W` with `x ^ n · z ∈ C`. Mathematically (the module does not prove this), the condition
  says that the image of `x` in `G_W / Z_W` generates a relatively compact subgroup. One direction
  holds because the image of a compact set is compact. The other holds because the quotient map
  of locally compact groups is open, so compact subsets of `G_W / Z_W` lift to compact subsets of
  `G_W`. At nonarchimedean places it is the usual condition that the element lies in a compact
  open subgroup modulo `Z_W`.
- `GlobalCentralTorus.BoundedClasses Z W` is the set `K(G_W)` of bounded conjugacy classes of
  `G_W / Z_W`. Its classes come from the module `Langlands.Stabilization.Geometric.OrbitalClasses`.
  There, for a family `H` of subgroups, `Z.orbit H j x` is the set of all points
  `⟨j, z · h x h⁻¹⟩` of `G.Points W` with `z ∈ Z_W` and `h ∈ H j`, and `Z.Classes H` is the set of
  these orbits. Here `H j` is the whole group `G.ComponentPoints W j` for every `j`. So a class is
  the inverse image in `G_W` of a conjugacy class of `G_W / Z_W`, on one tuple of components. A
  class belongs to `BoundedClasses Z W` when it contains an element that is bounded modulo `Z_W`.
  Mathematically, boundedness is invariant under conjugation and under multiplication by `Z_W`,
  so every element of a bounded class is bounded. The module does not prove this.
- `GlobalCentralTorus.unramifiedClasses Z V S` is `BoundedClasses Z (S \ V)`.

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§2, p. 31. For finite sets of valuations `V ⊆ S`, write `G^V_S` for the product over
`v ∈ S \ V`, and `Ḡ^V_S = G^V_S / Z^V_S`. Arthur writes `K(Ḡ^V_S)` for the set of bounded
conjugacy classes of `Ḡ^V_S`. This is `unramifiedClasses Z V S`. Arthur's sets
`K^V_ell(G,S)` and `K^V_unip(G,S)` are subsets of it. So are the arguments `k` of the unramified
weighted orbital integrals `r^G_M(k) = J_M(σ^V_S(k), u^V_S)` in the geometric expansion (2.8).
For a `K`-group, Arthur's conventions of §4 take classes in each component of `G^V_S`
separately. That is why every class lies over a single tuple of local components.
