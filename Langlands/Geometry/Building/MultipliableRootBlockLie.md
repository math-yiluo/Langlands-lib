# The root-block lattices of a multipliable root

Lean module: `Langlands.Geometry.Building.MultipliableRootBlockLie`.

Let `a` be a relative root of `P : ParahoricBuildingData G` with `2a` a relative root. The
module describes the lattice `u_{a,x,t} + u_{2a,x,t}` (`rootBlockLie`) of
`P.lieFiltrationData hZ hU hOrder hP` at depth `t > 0` as `θV(U_{a,x,t}) + θW(U_{2a,x,t})`. Here
`θV` is a point-to-Lie map of the quotient `U_a/U_{2a}` and `θW = doubleRootPointLie` (module
`MultipliableRootPointLie`). It assumes two descriptions:

- the Lie lattices of the root models `𝒰_ψ` for affine roots `ψ` with derivative `a`
  (`MultipliableRootModelLieImage`);
- the depth-zero fixer in the root groups over the maximal unramified extension
  (`UnramifiedRootFiberOneStabilizerStatement`, module
  `KPUnramifiedRootFiberOneStabilizerStatement`). This gives the Lie lattices of the root models
  for affine roots with derivative `2a` through `rootModelLieImage_of_oneStabilizer` (module
  `RootModelUnramifiedLattice`).

Combined with `multipliableRootBlock_hasMoyPrasadQuotientIso` (module
`MultipliableRootBlockCentralSplitting`), this proves `MultipliableRootBlockIsomorphismStatement`
(module `KPMultipliableRootBlockIsomorphism`) from these two inputs. That is the root-block part
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1 (1), for
multipliable roots. The model Lie lattices are those of KP §C.4 and §C.5.4. The formulation and
proofs are internal to the Library.

## Definitions

- `IsQuotientPointLie hP α h2a θV`: the properties of a map `θV : G(F) → Lie(G)` used for the
  multipliable root blocks. It is additive on `U_a(F)` (`map_mul`), its kernel there is `U_{2a}(F)`
  (`eq_zero_iff`), and `θV(g) + θW(w) = 0` with `g ∈ U_a(F)`, `w ∈ U_{2a}(F)` forces `θW(w) = 0`
  (`disjoint`). `IsQuotientPointLie.map_one`: `θV(1) = 0`.
- `MultipliableRootModelLieImage hU hP α h2a θV`: for every affine root `ψ` with derivative `a`,
  the Lie lattice `affineRootModelLie ψ` of the chosen root model `𝒰_ψ` is
  `{θV(g) + θW(w) : g, w ∈ U_ψ, w ∈ U_{2a}(F)}`.
- `MultipliableRootModelLieImageStatement`: for every `F`, `G`, `P` satisfying the apartment
  axioms, and multipliable `a`, there is a `θV` with `IsQuotientPointLie` and
  `MultipliableRootModelLieImage`. This is an internal intermediate statement. The module
  `MultipliableRootChartLie` reduces it to the existence of adapted charts.

## Results

- `doubleRootPointLie_one`, `doubleRootPointLie_mul`, `eq_one_of_doubleRootPointLie_eq_zero`,
  `rootQuotientPointLie_one`: elementary properties of the two maps.
- `isQuotientPointLie_rootQuotientPointLie`: the map `rootQuotientPointLie` (module
  `MultipliableRootPointLie`) satisfies `IsQuotientPointLie`.
- `mem_rootBlockLie_iff hfix hZ hU hOrder hP x α h2a θV hθ hmult t ht X`: for `t > 0`,
  `X ∈ rootBlockLie x α t` iff `X = θV(g) + θW(w)` with `g ∈ U_{a,x,t}` and `w ∈ U_{2a,x,t}`.
- `multipliableRootBlockIsomorphism_of_rootModelLie hfix hmult`:
  `MultipliableRootBlockIsomorphismStatement` from `UnramifiedRootFiberOneStabilizerStatement` and
  `MultipliableRootModelLieImageStatement`.

## Proof of `mem_rootBlockLie_iff`

The right side is an additive subgroup `T`: `U_{2a}(F)` is central in `U_a(F)`, and both maps are
additive. For affine roots `ψ` with derivative `2a`, the lattice of `𝒰_ψ` is `θW(U_ψ)`
(`affineRootModelLie_eq_image` with `rootModelLieImage_of_oneStabilizer`).

- `rootBlockLie ⊆ T`. The lattice is spanned by the lattices of the affine roots `ψ` with
  derivative `a` or `2a` and `ψ(x) ≥ t`. For derivative `a` use `hmult`, `U_ψ = U_{a,x,ψ(x)}`
  (`affineRootGroup_eq_filtration`) and, for the central part, axiom V 4
  (`mem_filtration_two_nsmul_iff`: `U_{a,x,ψ(x)} ∩ U_{2a}(F) = U_{2a,x,2ψ(x)} ⊆ U_{2a,x,t}`).
  For derivative `2a` use the description above.
- `T ⊆ rootBlockLie`. If `g ∉ U_{2a}(F)`, then by `exists_affineRoot_mul_mem` (module
  `MultipliableRootQuotientJumps`) some `g w₀` with `w₀ ∈ U_{2a}(F)` lies in an affine root group
  `U_ψ` with derivative `a` and `ψ(x) ≥ t`. Then `θV(g) = θV(g w₀)` lies in the lattice of `𝒰_ψ`.
  If `w ≠ 1`, then `w` lies in an affine root group with derivative `2a` and value at least `t`
  (`exists_affineRoot_of_mem_filtration`, since `4a` is not a root), so `θW(w)` lies in its
  lattice.
