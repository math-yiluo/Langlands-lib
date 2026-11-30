# Smooth models of a multipliable root group with an adapted extension

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergModelComparison`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `U` be the root group of a multipliable relative root over a field `k`, with a
Heisenberg normal form `N` and natural vector coordinates `e`, `e'` in which the cocycle is
bilinear. Let `M` be a smooth integral model of `U` over a domain `R` with fraction field `k`.
Let `(A, L)` be a domain and its fraction field extending `(R, k)`, with `A ∩ k = R` inside `L`
(`hintersection`). Suppose the integral points over `A` of the base change `M ⊗_R A` are those
of the model `D.model` of adapted chart data `D` over `A` (module
`RootHeisenbergAdaptedModel`). This module then describes the integral points of `M` in the
chart coordinates over `k`. If moreover, over `A`, homomorphisms of generic fibres preserving
integral points extend to homomorphisms of smooth models (`hext`,
`IntegralModel.HasSmoothHomExtension`), it describes the Lie lattice of `M` in the first-order
chart coordinates over `k`.

The Library applies this with `R = 𝒪_F` and `A` the integers of the maximal unramified
extension, to compute the Lie lattices of the root group models `𝒰_ψ` from their points over
the maximal unramified extension. Compare the Lie algebras of the root group models in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §C.5.4. The formulation is
internal to the Library.

## First-order chart coordinates

- `ΓSpecIso_hom_epsSection`: the section `ε z` of `Spec L[ε]`, read through `ΓSpecIso`.
- `basePointsEquiv_vec_affineMap`, `basePointsEquiv_center_affineMap`: chart coordinates of
  points of `U_L` are natural in the coefficient algebra.
- `fst_basePointsEquiv_vec`, `fst_basePointsEquiv_center`: the chart coordinates of a tangent
  vector of `U_L` have no constant term, since it reduces to `1`.
- `basePointsEquiv_dualTest_eq_iff`: a tangent vector `Y` of `U_L` has chart coordinates
  `(ε v, ε w)` iff `genericLieVec Y = v` and `genericLieCenter Y = w`.

## Comparison

- `mem_lieLattice_iff_lieVec A L hintersection hext M hM D hpts X`. Assume `hext`: over `A`,
  homomorphisms of generic fibres preserving integral points extend to smooth models
  (`IntegralModel.HasSmoothHomExtension`). Then a tangent vector `X` of `U` lies in `Lie(M)`
  iff `lieVec X` and `lieCenter X`, pushed to `L`, are `B_V a` and `B_W b` for some `a ∈ Aᵈ`,
  `b ∈ Aᵐ`.

  Proof. `M ⊗_R A` and `D.model` are smooth with the same integral points, so they have the
  same Lie lattice (`IntegralModel.lieLattice_eq_of_integralPoints_eq`). By the descent of Lie
  lattices (`mem_lieLattice_of_baseChangeMap_mem_of_range_iff` and
  `baseChangeMap_mem_lieLattice`, module `LieLatticePointDescent`), `X ∈ Lie(M)` iff its base
  change lies in `Lie(D.model)`. Then use the
  chart description `AdaptedChart.mem_lieLattice_iff` (module `RootHeisenbergAdaptedModelLie`)
  and `genericLieVec_baseChangeMap`, `genericLieCenter_baseChangeMap`.
- `mem_integralPoints_iff_ratVec A L hintersection M D hpts g`: a rational point `g` of `U` lies
  in `M(R)` iff `ratVec g` and `ratCenter g`, pushed to `L`, are `B_V a` and `B_W b + q(a)`. The
  proof uses `IntegralModel.mem_integralPoints_rationalExtend_iff`,
  `AdaptedChart.mem_integralPoints_iff` (module `RootHeisenbergAdaptedModelPoints`) and
  `chartVec_rationalExtend`, `chartCenter_rationalExtend`.
- `eq_zero_of_matrixVec_eq_zero`: an invertible matrix has trivial kernel on row vectors.
- `mem_integralPoints_iff_ratCenter_of_ratVec_eq_zero`: for `g` with `ratVec g = 0`,
  `g ∈ M(R)` iff `ratCenter g`, pushed to `L`, is `B_W b` with `b ∈ Aᵐ`. Here `a = 0` by
  `eq_zero_of_matrixVec_eq_zero`, and `q(0) = 0`.
