# Chart point-to-Lie maps of multipliable roots

Lean module: `Langlands.Geometry.Building.MultipliableRootChartLie`.

Let `a` be a relative root of `P : ParahoricBuildingData G` with `2a` a relative root, let
`U = U_a` be its chosen root group, and `U₂ = U_{2a}`. A *chart* for `a` consists of:

- a Heisenberg normal form of `U` (module `RootHeisenbergNormalForm`);
- natural vector coordinates on `U/U₂`;
- the weight coordinates of `U₂` used by `doubleRootPointLie`;

such that the cocycle is bilinear. Its point-to-Lie map `θV` sends `j(u)` to the image under
`dj` of the tangent vector with chart coordinates `(x(u), 0)`, where `x(u)` is the vector chart
coordinate of `u`.

The module proves two things. First, `θV` is a point-to-Lie map of the quotient
(`IsQuotientPointLie`, module `MultipliableRootBlockLie`). Second, the Lie lattice of the root
model `𝒰_ψ` is `θV(U_ψ) + θW(U_ψ ∩ U_{2a}(F))` as soon as the integral points of `𝒰_ψ` over the
integers of `F^ur` are those of the model of adapted chart data. Together with
`UnramifiedRootFiberOneStabilizerStatement`, this reduces
`MultipliableRootBlockIsomorphismStatement` (module `KPMultipliableRootBlockIsomorphism`) to the
existence of such charts (`MultipliableRootAdaptedChartStatement`). Compare the Lie algebras of
the root group models in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.4.5
and §C.5.4, which enter the Lie algebra filtrations of KP §13.3. The formulation and proofs are
internal to the Library.

## Charts

- `rationalPoints_map_comp'`: `rationalPoints.map (f ≫ g) = rationalPoints.map g ∘ rationalPoints.map f`.
- `doubleRootCoordinates hP α h2a`: the weight coordinates of the root group of `2a`
  (`rootGroupWeightCoordinates`).
- `MultipliableRootChart hP α h2a`: a chart, with fields `N`, `d`, `e`, `he` and `hb`.
- Namespace `MultipliableRootChart`, for a chart `Ch`:
  - `Ch.lie v c`: the tangent vector of `U` with chart coordinates `(v, c)` (`lieOf`).
    `lieVec_lie`, `lieCenter_lie`, `lie_add`, `lie_zero`, `lie_eq_lie_iff` and `lie_eq_zero_iff`
    say that `Ch.lie` is an additive bijection `Fᵈ × Fᵐ → Lie(U)`.
  - `Ch.vec u`, `Ch.center u`: the chart coordinates of a rational point of `U`. `vec_mul`: the
    vector coordinate is additive.
  - `Ch.quotientPointLie`: the map `θV`. It is `0` off `U_a(F)`, and `quotientPointLie_map` gives
    its value at `j(u)`.
  - `map_mem_double_iff`: `j(u) ∈ U_{2a}(F)` iff `Ch.vec u = 0` (`ratVec_eq_zero_iff`).
  - `inclusion_comp`, `map_doubleRoot`: the inclusion of `U₂` in the normal form composed with
    `j` is the chosen root group inclusion of `2a`, also on tangent vectors.
  - `map_inclusion_rootGroupPointLie`, `map_inclusion`, `doubleRootPointLie_map_inclusion`: for
    a point `w` of the root group of `2a`, `θW(j₂(w))` is `dj(Ch.lie 0 (coordinates of w))`.
  - `isQuotientPointLie`: `θV` satisfies `IsQuotientPointLie`. It is additive since the vector
    chart coordinates are; its kernel on `U_a(F)` is `U_{2a}(F)` by `map_mem_double_iff`; and
    disjointness holds because `θV(g) + θW(w) = dj(Ch.lie x c)`, where `dj` and `Ch.lie` are
    injective.
  - `center_inclusion`, `exists_eq_inclusion`: chart coordinates of points from `U₂`, and points
    of `U` mapping into `U_{2a}(F)` come from the root group of `2a`.

## Reduction to adapted integral points

Over `𝒪 = fixedFieldIntegers F`, with fraction field `K = F^ur`:

- `affineRootModelLie_iff_of_integralPoints_eq hU ψ Ch D hpts X`: suppose the integral points of
  `(affineRootModel ψ).baseChangeUnramified` are those of `D.model` for adapted chart data `D`
  of the chart. Then `X ∈ affineRootModelLie ψ` iff `X = θV(g) + θW(w)` with `g, w ∈ U_ψ` and
  `w ∈ U_{2a}(F)`.

  Proof. By `mem_lieLattice_iff_lieVec` (module `RootHeisenbergModelComparison`), a tangent
  vector `Y` of `U` lies in `Lie(𝒰_ψ)` iff its chart coordinates are `B_V a`, `B_W b` over `K`
  with `a`, `b` integral. Given such `Y`, `exists_mem_integralPoints_ratVec_eq` (module
  `RootHeisenbergUnramifiedDescent`) gives `u ∈ 𝒰_ψ(𝒪_F)` with vector coordinate the vector
  coordinate of `Y`. `mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero` gives `w₀ ∈ 𝒰_ψ(𝒪_F)`
  in `U₂` with central coordinate that of `Y`. Then `dj(Y) = θV(j(u)) + θW(j(w₀))`, and
  `j(𝒰_ψ(𝒪_F)) = U_ψ` (`affineRootModel_integralPoints`). Conversely, for `g = j(u)` and
  `w = j(w₀)` in `U_ψ`, the tangent vector with chart coordinates `(vec u, center w₀)` lies in
  `Lie(𝒰_ψ)` by the same criteria.
- `HasAdaptedIntegralPoints hU Ch`: for every affine root `ψ` with derivative `a`, adapted chart
  data `D` exist with the integral points of `(affineRootModel ψ).baseChangeUnramified` equal to
  those of `D.model`.
- `multipliableRootModelLieImage_of_hasAdaptedIntegralPoints`: such a chart gives
  `MultipliableRootModelLieImage` for `θV = Ch.quotientPointLie`.
- `MultipliableRootAdaptedChartStatement`: every multipliable relative root of every `P`
  satisfying the apartment axioms has a chart with adapted integral points. This is an internal
  intermediate statement; the module `MultipliableRootAdaptedChart` proves it from
  `UnramifiedRootFiberOneStabilizerStatement`.
- `multipliableRootModelLieImageStatement_of_adaptedChart`,
  `multipliableRootBlockIsomorphism_of_adaptedChart hfix h`:
  `MultipliableRootModelLieImageStatement`, and then `MultipliableRootBlockIsomorphismStatement`
  from `UnramifiedRootFiberOneStabilizerStatement` (with
  `multipliableRootBlockIsomorphism_of_rootModelLie`).
