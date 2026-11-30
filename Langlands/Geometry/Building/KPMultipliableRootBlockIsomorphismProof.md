# The Moy–Prasad isomorphism for root blocks of multipliable relative roots: proof

Lean module: `Langlands.Geometry.Building.KPMultipliableRootBlockIsomorphismProof`.

## Statement proved

`multipliableRootBlockIsomorphism : MultipliableRootBlockIsomorphismStatement.{u}` (statement
module `KPMultipliableRootBlockIsomorphism`). Let `F` be a nonarchimedean local field and
`P : ParahoricBuildingData G` satisfy the apartment axioms. Let `x` be a point of the apartment
and `a` a relative root that is not twice a relative root, with `2a` a relative root. For
`0 < r ≤ s ≤ 2r`,

`U_{a,x,r}U_{2a,x,r} / U_{a,x,s}U_{2a,x,s} ≅ (u_{a,x,r} + u_{2a,x,r}) / (u_{a,x,s} + u_{2a,x,s})`,

where the lattices are those of `P.lieFiltrationData hZ hU hOrder hP`. This is the root-block
component of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1 (1),
for multipliable roots. The theorem proves the statement exactly, at an arbitrary universe, with
no hypothesis beyond those of the statement.

## Proof

The theorem applies `multipliableRootBlockIsomorphism_of_oneStabilizer` (module
`MultipliableRootAdaptedChart`) to `unramifiedRootFiberOneStabilizer` (module
`KPUnramifiedRootFiberOneStabilizerProof`). The latter proves
`UnramifiedRootFiberOneStabilizerStatement`: the depth-zero fixer of a lifted apartment point in
a relative root group over `K = F^ur`.

The argument runs through these modules:

1. **Group side** (`MultipliableRootBlockCentralSplitting`). `U_{2a}(F)` is central in `U_a(F)`,
   and `U_{a,x,r} ∩ U_{2a}(F) = U_{2a,x,2r} ⊆ U_{2a,x,s}` (axiom V 4). An abstract criterion
   for central products therefore reduces the isomorphism to describing the lattices. One needs,
   for `t > 0`, `u_{a,x,t} + u_{2a,x,t} = θV(U_{a,x,t}) + θW(U_{2a,x,t})`, for a point-to-Lie
   map `θV` of `U_a/U_{2a}` and the point-to-Lie map `θW` of the vector group `U_{2a}`
   (`MultipliableRootPointLie`).
2. **Lattice side** (`MultipliableRootBlockLie`, `MultipliableRootQuotientJumps`). The lattice
   identity follows from the Lie lattices of the root models: `Lie(𝒰_ψ) = θW(U_ψ)` for affine
   roots `ψ` with derivative `2a` (`rootModelLieImage_of_oneStabilizer`), and
   `Lie(𝒰_ψ) = θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))` for derivative `a`. The filtration of
   `U_a(F)/U_{2a}(F)` jumps only at values of affine roots.
3. **Charts** (`MultipliableRootChartLie`). In the chart coordinates of a Heisenberg normal form
   of `U_a`, the Lie lattice for derivative `a` is computed from the integral points of `𝒰_ψ`
   over the integers of `K`. These must be those of an explicit smooth model, a vector bilinear
   coordinate group with a quadratic coordinate change (`RootHeisenbergAdaptedModel`,
   `RootHeisenbergAdaptedModelPoints`, `RootHeisenbergAdaptedModelLie`,
   `RootHeisenbergModelComparison`, `RootHeisenbergUnramifiedDescent`). Lie lattices are
   descended from `𝒪_K` to `𝒪_F` (`LieLatticePointDescent`, `VectorModelLieComparison`).
4. **Adapted integral points** (`MultipliableRootAdaptedChart`,
   `RootHeisenbergAdaptedModelExistence`, `VectorBilinearCoordinateNormalForm`). The integral
   points of `𝒰_ψ` over `𝒪_K` have the required form. In chart coordinates they are stable under
   the torus scalings `(x, w) ↦ (u x, u² w)`, `u ∈ 𝒪_K^×`. A point with vanishing vector
   coordinate is integral exactly when its central coordinate lies in a lattice, by
   `UnramifiedRootFiberOneStabilizerStatement` and `RootFiberCoordinateLattice`. The vector
   coordinates of the integral points form a lattice: they have a common denominator (`GenericCoordinateDenominator`)
   and span `K^d` by conjugation with `ν(ϖⁿ)`, `ν` the coroot of `2a`. The quadratic normal form
   of such subgroups gives the model.
