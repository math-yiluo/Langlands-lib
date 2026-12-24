# The Galois group and the twisted action on `K`-points of an inner form

The module `Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois` (namespace
`Langlands.Endoscopy.LocalDuality.InnerFormGalois`) connects the data of
`Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement` with the abstract
framework of `Langlands.GroupTheory.ContinuousH1Finiteness`. Here `F` is a field,
`K` an `F`-algebra field, `Γ = Gal(K/F) = K ≃ₐ[F] K` with its Krull topology,
`G` and `Z` group schemes over `Spec F`, and `G(K) = G.affinePoints (CommAlgCat.of F K)`
with the Galois action `σ • g` of `Langlands.GroupScheme.GaloisPoint.coefficientAction`
(composition of the point with `Spec σ`).

## Property (F) of the Galois group

`hasFiniteCocycles`: if `K` is a separable closure of `F` and `F` is a
nonarchimedean local field of characteristic `0`, or `F ≅ ℝ`, or `F ≅ ℂ` (the
three cases of the hypothesis of the target statement), then
`HasFiniteCocycles Γ`: every smooth action of `Γ` on a finite group has
finitely many locally constant cocycles (Serre, *Galois cohomology*, III §4.1,
Theorem 4 (i)).

* Nonarchimedean case: the Library theorem
  `Langlands.LocalField.finiteContinuousGaloisCocycles` (finiteness of
  continuous cocycles with values in a finite discrete group, for an algebraic
  closure `K`), applied with the discrete topology on the finite group. A
  separable closure of a field of characteristic `0` is an algebraic closure
  (Mathlib instance for perfect fields), and locally constant maps are
  continuous.
* Archimedean cases: `Γ` is finite
  (`Langlands.Endoscopy.Rigid.ArchimedeanGalois.finite_of_archimedean`), so
  there are finitely many functions `Γ → W` at all.

## Smoothness of the Galois action

`isLocallyConstant_smul`: if `K/F` is algebraic and `G` is affine and locally
of finite type over `F`, then `σ ↦ σ • g` is locally constant for every
`g ∈ G(K)`. The coordinate ring of `G` is a finitely generated `F`-algebra
(`Langlands.AlgebraicGeometry.PointTopology.affineCoordinate_finiteType_iff`),
so the coordinates of `g` (an `F`-algebra map to `K`,
`Langlands.GroupScheme.GaloisPoint.coordinates`) are fixed by the fixing
subgroup of a finite subextension
(`Langlands.GroupScheme.IdentityComponent.exists_finite_fixing_algHoms`). That
subgroup is open, it fixes `g` by `GaloisPoint.coordinates_conjugate` and the
injectivity of the coordinates, and `σ • g` is constant on its left cosets.

## The twisted action

Let `z : Z → G` be central (`Langlands.GroupScheme.IsCentral`) and
`c : Γ → G(K)` such that `c(στ)⁻¹ (c(σ) σ(c(τ)))` lies in the image of `Z(K)`
for all `σ, τ`, as in the target statement.

* `commute_target`: the image in `G(K)` of a `K`-point of `Z` commutes with
  every element of `G(K)` (`Langlands.GroupScheme.commute_of_mem_center`).
* `defect_commute`: hence the defect `c(στ)⁻¹ (c(σ) σ(c(τ)))` is central in
  `G(K)`.
* `innerAct z c hz hc : Γ →* MulAut G(K)`: the twisted action
  `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹`, the product of conjugation by `c(σ)` with the
  Galois action (`MulDistribMulAction.toMulAut`). It is a homomorphism because
  the defect is central: `c(1)` is itself the defect at `(1, 1)`, and
  `c(σ) σ(c(τ)) = c(στ) d` with `d` central gives
  `σ ⋆ (τ ⋆ g) = (στ) ⋆ g`. `innerAct_apply` records the formula
  (definitionally).
* `innerAct_isSmooth`: for `c` locally constant, `K/F` algebraic and `G` affine
  of finite type, the twisted action is smooth, since products and inverses of
  locally constant maps are locally constant.
* `conclusion_of_hasFiniteH1`: `HasFiniteH1 (innerAct z c hz hc)` is,
  definitionally, the conclusion of `InnerFormH1FiniteStatement` for `G`, `Z`,
  `z` and `c`.
