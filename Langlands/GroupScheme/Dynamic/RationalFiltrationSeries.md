# The rational filtration of a dynamic unipotent subgroup as a central series

Module `Langlands.GroupScheme.Dynamic.RationalFiltrationSeries`.

Let `G` be a smooth affine group scheme over a field `k` and `χ : 𝔾ₘ ⟶ G` a cocharacter.
The module `Langlands.GroupScheme.Dynamic.UnipotentRationalFiltration` defines the decreasing
filtration `rationalFiltration G χ j` of the rational points of `G`: step `j` is the group of
rational points of the weight filtration of the conjugation action of `χ` in weights `≥ j + 1`,
and step `0` is the group of rational points of the dynamic unipotent subgroup `U_G(χ)`
(`rationalFiltration_zero`). This module packages that filtration as an instance of
`Langlands.GroupTheory.CentralSeriesCoordinates` on the group `H = rationalFiltration G χ 0`.
The layers are finite coordinate spaces `Fin (m j) → k`.

This is the familiar statement that `U_G(χ)(k)` has a central series whose successive
quotients are the rational points of vector groups, namely the layers of weight `j + 1`.
The Lean proof does not use Lie algebras. It uses the coordinates of the module
`UnipotentRationalFiltration`, which come from a weight-adapted presentation of the coordinate
ring.

## Declarations

- `GradedCoordinates.exists_centralSeriesCoordinates G χ hG`: for `G` smooth (`hG`) there are
  dimensions `m : ℕ → ℕ` and a structure
  `𝓕 : CentralSeriesCoordinates (rationalFiltration G χ 0) (fun j => Fin (m j) → k)` whose steps
  are exactly `(rationalFiltration G χ j).subgroupOf (rationalFiltration G χ 0)`.

## Proof

`exists_aeval_bijective_cyclicTail` (module `Langlands.GroupScheme.Rational.TorusWeightPolynomial`)
gives coordinates `x i` of degrees `dd i` on the coordinate ring. The rational coordinate
`ratCoord G χ x p i` of a point `p` of `H` is the value of `x i` at `p`, and the rational point
`ratPoint G χ x hbij v` has prescribed coordinates `v`. In these coordinates:

- `m j` is the number of indices `i` with `dd i = j + 1`, enumerated by `Fintype.equivFin`. The
  coordinate map `coord j p` reads off the coordinates of degree `j + 1`.
- `length` is the largest degree `sup dd`, and `rationalFiltration_eq_bot` shows that the step
  at the largest degree is trivial.
- `coord_mul` is `ratCoord_mul`: on step `j` the coordinates of degree `j + 1` add under
  multiplication.
- `coord_eq_zero_iff` combines `mem_rationalFiltration_iff_ratCoord` for `j` and `j + 1`: a point
  of step `j` lies in step `j + 1` exactly when its coordinates of degree `j + 1` vanish.
- `exists_coord_eq` takes the rational point `ratPoint` whose coordinates are the given vector in
  degree `j + 1` and `0` elsewhere (`ratPoint_mem`, `ratCoord_ratPoint`).
- `commutator_mem` is `weightFiltration_commutator_mem` (module
  `Langlands.GroupScheme.Rational.WeightSupportCongruence`), applied with the semigroup
  commutator theorem `semigroupCommutator` to the weights `1` and `j + 1`. A point of `H`
  (weight `≥ 1`) and a point of step `j` (weight `≥ j + 1`) have commutator of weight
  `≥ j + 2`, so the commutator lies in step `j + 1`.
