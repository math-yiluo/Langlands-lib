# Elements trivial at one place of an adelic cover

This module collects facts about the elements of an adelic cover whose base coordinate at one
place is trivial or mirabolic. They serve a proposed one-place version of a density step in
Kazhdan and Patterson's proof of Theorem II.2.5(a) of *Metaplectic forms* (Publ. Math. IHÉS 59,
1984, §II.2, pp. 125–126).

In the source, `S` is a finite set of places, `G̃_S` the cover of `∏_{v ∈ S} GL_{r+1}(K_v)`,
`θ : V_{0,S} → ℂ` the `Γ_S`-invariant linear form on the representation `V_{0,S}` given by the
theory of Eisenstein series, and `T(1) = T_S` the tensor product of the cuspidal pieces of the
local components; for `g ∈ G̃_S` the subspace `T(g)` is the translate `π₀(g⁻¹) T_S`. The authors
show that `θ` vanishes on `T(1)`, hence on every `T(γ)`, `γ ∈ Γ_S`, by `Γ_S`-invariance. Since
`Γ_S^* P̃_S Z̃_S⁰` is dense in `G̃_S`, `θ` vanishes on every `T(g)`, hence on their span; this span
is `G̃_S`-invariant, so `θ = 0`.

The theorem `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one` below is the one-place
analogue for functions on the adelic cover. Its initial vanishing is on the kernel of
`placeCoordinate v`, the elements whose base coordinate at `v` is trivial. Invariance under the
rational lift and the density theorem of the module `AdelicPlaceDensity` extend the vanishing to
the whole cover. The Lean statements and proofs are this module's own; all results are proved.

## Restricted products of local covers

Let `D : RestrictedProductCocycleData K A` be the data of a restricted product of local central
extensions `(D.localCocycle i).Extension` of groups `G i`, with adelic cover
`D.cocycle.Extension`. `D.placeCoordinate i` is the base coordinate at `i` (module
`AdelicPlaceDensity`), and `D.localEmbedding i` embeds the local cover at `i`.

- `mul_localEmbedding_comm_of_placeCoordinate_eq_one`: an element `e` with
  `D.placeCoordinate i e = 1` commutes with every `D.localEmbedding i x`. Write
  `e = D.coverMap y`. The coordinate `y i` lies over `1`, so it is central in the local cover
  (`ker_projection_le_center`), and the coordinates at the other indices meet only the identity.
- `exists_eq_mul_localEmbedding`: every `e` equals `y * D.localEmbedding i g`. Here `g` is any
  element of the local cover over `D.placeCoordinate i e`, and `D.placeCoordinate i y = 1`.

## Number fields

Now `D` is the data for the tame adelic covers of `GL_r` over a number field `K`. The places are
`KTheory.NumberFieldPlace K` and the completions are `placeCompletion K v`.

- `placeCoordinate_eq_kpAdelicGLEval`: `D.placeCoordinate v e` is the local matrix at `v`
  (`kpAdelicGLEval`) of the projection `kpNumberFieldAdelicProjection D e` to `GL_r(𝔸_K)`.
- `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one`. The local covers carry group
  topologies. Assume the lifted levels are open at almost all places and the projection of the
  local cover at `v` is an open map. Let `σ` send each `γ ∈ GL_r(K)` to an element of the adelic
  cover over `γ`. Let `φ` be continuous for `D.adelicTopology`, with `φ (σ γ * e) = φ e`, and
  `φ y = 0` whenever `D.placeCoordinate v y = 1`. Then `φ = 0`. The set of `e` with
  `D.placeCoordinate v (σ γ * e) = 1` for some `γ` is dense
  (`kpNumberField_dense_setOf_exists_placeCoordinate_rational_mul_eq_one`, module
  `AdelicPlaceDensity`). `φ` vanishes on it by invariance, hence everywhere by continuity.

## The mirabolic preimage at a place

For `GL_{r+1}`, `kpPlaceMirabolicPreimage D v` is the subgroup of the adelic cover of the
elements whose base coordinate at `v` lies in the mirabolic subgroup
`GeneralLinear.mirabolic r (K_v)`, that is, has the last row of the identity.

- `mem_kpPlaceMirabolicPreimage`: membership unfolds to that condition.
- `mem_kpPlaceMirabolicPreimage_of_placeCoordinate_eq_one`: the elements with trivial base
  coordinate at `v` belong to it.
- `exists_eq_mul_localEmbedding_of_mem_kpPlaceMirabolicPreimage`: each element of it is
  `y * D.localEmbedding v g`. Here `D.placeCoordinate v y = 1` and `g` lies over a mirabolic
  matrix of `GL_{r+1}(K_v)` (from `exists_eq_mul_localEmbedding`).
- `mem_kpPlaceMirabolicPreimage_of_mem_upperUnipotent`: it contains every element over an adelic
  upper unitriangular matrix. The proof goes through `kpAdelicGLEval_mem_mirabolic_of_mem_upperUnipotent`:
  the local matrix of such a matrix is upper unitriangular, hence mirabolic.
- `mem_kpPlaceMirabolicPreimage_of_isMir`: it contains every element over a rational matrix `γ`
  with `IsMir r γ` (last row that of the identity). The local image of such a `γ` is mirabolic
  (`map_mem_mirabolic_of_isMir`), and the base coordinate of an element over a rational matrix is
  its local image (`placeCoordinate_eq_of_kpNumberFieldAdelicProjection_eq_rational`).

## Proposed use

In a proposed one-place argument for Theorem II.2.5(a), the subgroup is
`H = kpPlaceMirabolicPreimage D v`, and each hypothesis has its own role.

- Decomposition and commutation. The elements of `H` are `y * D.localEmbedding v g` with `g` over
  a mirabolic matrix and `y` commuting with the local cover at `v`. This lets a local cuspidal
  piece at `v` supply the vanishing, on `H`, of the constant terms of the automorphic functions
  it produces.
- Whittaker coefficients. `H` contains the lifted upper unitriangular group and the lifted
  rational mirabolic matrices. These are the subgroup requirements of the vanishing theorem for
  compatible lifts, `CompatibleBorelLift.eq_zero_of_borelWhittakerCoefficient_eq_zero` (module
  `GenuineCuspidalWhittaker.Vanishing`). If the Whittaker coefficient of such a function also
  vanishes on `H`, that theorem, under its continuity and invariance hypotheses, gives the
  vanishing of the function on `H`.
- Density. `H` contains the elements with trivial base coordinate at `v`.
  `kpNumberField_eq_zero_of_forall_placeCoordinate_eq_one` therefore extends the vanishing from
  `H` to the whole cover.
