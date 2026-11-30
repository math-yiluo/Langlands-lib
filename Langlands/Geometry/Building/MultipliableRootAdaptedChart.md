# Charts of multipliable roots with adapted integral points

Lean module: `Langlands.Geometry.Building.MultipliableRootAdaptedChart`.

This module proves `MultipliableRootAdaptedChartStatement` (module `MultipliableRootChartLie`)
from `UnramifiedRootFiberOneStabilizerStatement` (module
`KPUnramifiedRootFiberOneStabilizerStatement`). The first statement says that every multipliable
relative root `a` has a chart with adapted integral points. The second describes the depth-zero
fixer of a lifted apartment point in a relative root group over `K = F^ur`. The module deduces
`MultipliableRootBlockIsomorphismStatement` (module `KPMultipliableRootBlockIsomorphism`) from the
same statement.

Let `ψ` be an affine root with derivative `a` and `R_K` the integral points of the root model
`𝒰_ψ` over the integers `𝒪` of `K` (`(affineRootModel ψ).baseChangeUnramified.integralPoints`).
In the chart coordinates `(x, w)` over `K` of a Heisenberg normal form, the module shows:

1. `R_K` is stable under the scalings `(x, w) ↦ (u x, u² w)` by units `u` of `𝒪`. These are the
   conjugations by the points `ν(u)` of the coroot `ν` of `2a`, which fix every lifted apartment
   point.
2. A point of `U_a(K)` with vanishing vector chart coordinate lies in `R_K` if and only if its
   central chart coordinate lies in a lattice `B_W 𝒪ᵐ`, by
   `UnramifiedRootFiberOneStabilizerStatement`.
3. The vector chart coordinates of `R_K` form a lattice `B_V 𝒪ᵈ`.

The quadratic normal form `exists_adaptedChart_of_subgroup` (module
`RootHeisenbergAdaptedModelExistence`) then gives adapted chart data. This is the internal
substitute, in chart coordinates, for the explicit integral models of the root groups of
multipliable roots in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.4 and
§C.5. The proofs are internal to the Library.

## Results

Namespace `ParahoricBuildingData`:

- `exists_oneStabilizer_coordinateLattice hfix β hhigh z`: for a relative root `β` without higher
  multiples and an apartment point `z`, the points of `U_β(K)` fixing the lift of `z` in
  `G(K)^1` are, in the weight coordinates of `U_β` extended to `K`, the `𝒪`-combinations of the
  columns of an invertible matrix. This combines `UnramifiedRootFiberOneStabilizerStatement` with
  `exists_rootFiber_coordinateLattice` (module `RootFiberCoordinateLattice`).
- `map_mem_oneStabilizer_of_mem_characterValuationKernel`: points of the split torus over `K`
  whose character values all have valuation one fix every lifted apartment point
  (`map_mem_oneStabilizer`).
- `valuation_algebraMap_unit`: units of `𝒪` have valuation one.
- `exists_scaled_mem_integralPoints hU ψ N heW hb u hg`: point 1. The point
  `t = ν(u) ∈ S(K)` (`exists_unitCocharacterPoint`) lies in the character valuation kernel, and
  `⟨a, ν⟩ = 1`. Conjugation by `t` scales the chart coordinates by `u` and `u²`
  (`chart_act_baseChangeCoeff`). It preserves `R_K`, which is `U_a(K)` intersected with the
  one-stabilizer of the lift of a point `z` with `ψ(z) = 0`
  (`affineRootModel_baseChangeUnramified_map`).
- `exists_chartVec_denominator`: there is `b ≠ 0` in `𝒪` with `b · x ∈ 𝒪ᵈ` for the vector chart
  coordinates `x` of all points of `R_K`. The coordinates are regular functions on `U_K`
  (`exists_chartVec_eq_evaluation`), and regular functions have common denominators on integral
  points (`IntegralModel.exists_mul_evaluation_mem_range`, module
  `GenericCoordinateDenominator`).
- `exists_mem_integralPoints_ratVec_smul x`: every `x ∈ Fᵈ` has a nonzero multiple `c x` that is
  the vector chart coordinate of a point of `𝒰_ψ(𝒪_F)`. Take `g₀ ∈ U_a(F)` with vector chart
  coordinate `x` (`exists_ratVec_ratCenter`) and an integer `n ≤ x_a(g₀)` at a point `z` with
  `ψ(z) = 0`. Let `s = ν(ϖⁿ) ∈ S(F)` (`CocharacterUniformizer.cocharacterPoints`), so that
  `a(s) = ϖⁿ` (`rationalCharacterEval_cocharacterPoints`). Then `s⁻¹ g₀ s` has value
  `x_a(g₀) - n ≥ 0` at `z`, by compatibility of the valuation with `S(F)` (axiom V 6 on `S(F)`,
  `IsSplitTorusCompatible`). So it lies in `U_ψ = U_{a,z,0}` (`mem_affineRootGroup_iff`), the
  image of `𝒰_ψ(𝒪_F)` (`affineRootModel_integralPoints`). Its vector chart coordinate is
  `ϖ⁻ⁿ x` (`ratVec_act`).
- `exists_chartVec_eq_smul x`: the same over `K`, through the extension of points
  (`mem_integralPoints_rationalExtend_iff_unramified`, `chartVec_rationalExtend`).
- `exists_vec_lattice`: point 3. The vector chart coordinates of `R_K` form an `𝒪`-submodule
  `Λ` of `Kᵈ`. It contains `0` and is closed under addition (`chartVec_one`, `chartVec_mul`).
  It is closed under scalars because every element of `𝒪` is a sum of two units
  (`exists_units_add`; the residue field of `𝒪` is algebraically closed, hence infinite) and by
  point 1. `Λ` is finitely generated, since it lies in `b⁻¹ 𝒪ᵈ` (`exists_chartVec_denominator`)
  and `𝒪` is a discrete valuation ring, hence noetherian. It spans `Kᵈ` by
  `exists_chartVec_eq_smul`. So `Λ` is a lattice, and `Λ = B 𝒪ᵈ` for an invertible matrix `B`
  (`IntegralModel.exists_matrix_of_isLattice`). Then `B_V = Bᵀ` (`transposeUnit`,
  `matrixVec_transpose`).
- `exists_adaptedChart_integralPoints hU hP hfix ψ N heW hb`: adapted chart data `D` with
  `R_K = D.model.integralPoints`, from `exists_adaptedChart_of_subgroup` with points 1–3. For
  point 2: a point of `U_K(K)` with vanishing vector chart coordinate comes from `U_{2a}(K)`
  (`exists_eq_map_inclusion_of_chartVec_eq_zero`), and its central chart coordinate is its weight
  coordinate. So `exists_oneStabilizer_coordinateLattice` for `β = 2a` applies.
- `weightChart`, `hasAdaptedIntegralPoints_weightChart`: the chart built from a Heisenberg normal
  form and weight vector coordinates on the quotient has adapted integral points.

Top level:

- `multipliableRootAdaptedChart hfix : MultipliableRootAdaptedChartStatement`. It uses the
  Heisenberg normal form `RelativeRoot.nonempty_heisenbergNormalForm`, weight vector coordinates
  on the quotient (`weightVectorStructure`), and bilinearity of the cocycle in them
  (`isBilinearVectorPairing_cocycle`).
- `multipliableRootBlockIsomorphism_of_oneStabilizer hfix : MultipliableRootBlockIsomorphismStatement`,
  from `multipliableRootBlockIsomorphism_of_adaptedChart`.
