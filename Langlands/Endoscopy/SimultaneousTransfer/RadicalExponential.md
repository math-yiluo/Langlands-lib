# Exponential coordinates on a rational unipotent radical

Module: `Langlands.Endoscopy.SimultaneousTransfer.RadicalExponential`.

## Setting

`L : LeviCoordinates α β` (module `Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates`)
packages a rational twisted Levi `M` of a parabolic `P = M ⋉ U` in a connected reductive group
`G` over a nonarchimedean local field `F`, with a parabolic chart `L.chart`. The rational points
of the radical form the closed subgroup `L.chart.U` of `G(F)`, and the twisted Levi element
`y : M(F)` acts on it by the topological group automorphism `L.chart.adU y`. On the group
scheme `L.U`, the same element acts by the automorphism `L.action y`; on the radical Lie
algebra, realized as the dual-number kernel `Additive (lieKernel L.U F)`, it acts by the
`F`-linear map `Lie.targetMapLinear (L.action y).hom F`, with inverse
`Lie.targetMapLinear (L.action y).inv F`.

## Definitions

- `LeviCoordinates.coordinateAction L e y`: for a linear isomorphism
  `e : Additive (lieKernel L.U F) ≃ₗ[F] (Fin d → F)`, the map
  `e ∘ Lie.targetMapLinear (L.action y).hom F ∘ e⁻¹` on `F ^ d`, that is, the action of `y` on
  the radical Lie algebra in the coordinates `e`.

- `LeviCoordinates.ExpCoordinates L` is the proposition that there are a natural number `d`,
  a linear isomorphism `e : Additive (lieKernel L.U F) ≃ₗ[F] (Fin d → F)` and a homeomorphism
  `E : (Fin d → F) ≃ₜ L.chart.U` such that

  1. `E 0 = 1` and `E (-x) = (E x)⁻¹` for all `x`;
  2. `L.chart.adU y (E x) = E (e (Lie.targetMapLinear (L.action y).hom F (e⁻¹ x)))` and
     `(L.chart.adU y)⁻¹ (E x) = E (e (Lie.targetMapLinear (L.action y).inv F (e⁻¹ x)))` for
     all `y` and `x`;
  3. for every `y` there are `N : ℕ` and an antitone family `W : ℕ → Submodule F (Fin d → F)`
     with `W 0 = ⊤`, `W N = ⊥`, each `W k` mapped onto itself by
     `coordinateAction L e y`, and, for all `k`, all `a b` and all `wa wb ∈ W k`,

     `E⁻¹ (E (a + wa) * E (b + wb)) - E⁻¹ (E a * E b) - (wa + wb) ∈ W (k + 1)`.

The proposition is stated with the hypotheses of `LeviCoordinates`; the file states it and
does not prove it.

## Mathematical content

In characteristic zero, a unipotent algebraic group `U` over `F` has an exponential
isomorphism of varieties from its Lie algebra onto `U`, equivariant for automorphisms of `U`
and their differentials (Borel, *Linear algebraic groups*, 2nd ed., §7.3; Demazure–Gabriel,
*Groupes algébriques*, IV, §2, 4.1). Choosing a faithful representation of `U` by
unitriangular `n × n` matrices, the exponential is the truncated series
`exp X = ∑_{i < n} X ^ i / i!` on a space of strictly upper triangular matrices, and its
inverse is the truncated logarithm. Clause 1 holds because `exp (-X) = (exp X)⁻¹`, clause 2
because the exponential is natural for the automorphisms `L.action y`.

For clause 3, let `𝔫 ^ k` be the matrices supported on the superdiagonals of index at least
`k`. For `a, b` strictly upper triangular and `wa, wb ∈ 𝔫 ^ k` (`k ≥ 1`), expanding the
truncated series gives

`log (exp (a + wa) exp (b + wb)) ≡ log (exp a exp b) + wa + wb (mod 𝔫 ^ (k + 1))`,

since every monomial containing a factor from `𝔫 ^ k` and another factor from `𝔫 ^ 1` lies in
`𝔫 ^ (k + 1)`. The subspaces `𝔫 ^ k` need not be stable under the action of `y`, but their
largest stable subspaces `W k = {w | ∀ m : ℤ, B ^ m w ∈ 𝔫 ^ k}` for the linear action `B` of
`y` are, and the congruence passes to them because `B` commutes with `exp`, `log` and
products.

## Use

Clause 3 makes left translations and the twisted commutator map `u ↦ (adU y)⁻¹ (u⁻¹) * u`
triangular in the coordinates `E` along the flag `W`, with diagonal parts the identity,
respectively `1 - B⁻¹`, on the quotients `W k / W (k + 1)`. This is the input for computing
the Haar measure of `L.chart.U` and the Jacobian of the twisted commutator map in
`LeviJacobianStatement`.
