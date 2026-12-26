# Toral coordinates along a tower of fields

The module `Langlands.Endoscopy.Weighted.SplittingFieldTower` compares the
toral coordinates `toralCoordinate` (module
`Langlands.Endoscopy.Weighted.ScalarTorusCoordinates`) of a torus `T` over `F`
for a tower of fields `F → K → L`.

- `tower_point`: for an `L`-algebra `A` (compatibly an `F`- and `K`-algebra),
  the tower isomorphism `T_L ≅ (T_K)_L` (`towerIsoOf`) does not change the
  underlying `A`-point of `T`: after the base-change comparisons
  `Lie.affineBaseChangeEquiv` both sides give the same point.
- `characterValue_tower`: the character of `T_L` obtained from a character `χ`
  of `T_K` by extension along the tower (`towerCharacterOf`) takes at a point
  over `L` the value of `χ` at the corresponding point of `T_K`.
- `toralCoordinate_tower`: extending a tangent vector `t` of `T` from `K` to
  `L` (by `lieKernelMap` along `F`-algebra map `K → L`) and the character
  along the tower preserves the coordinate:
  `toralCoordinate F L T (t_L) (χ_L) = algebraMap K L (toralCoordinate F K T t χ)`.

The proofs follow `toralCoordinate.tower` in
`Langlands.Endoscopy.Weighted.ScalarTorusCoordinates`, which treats the
analogous comparison for a second field `E` in place of `F`. The character
value is unfolded through `Lie.characterValue_comp` and
`Lie.characterValue_baseChange`; the tangent vector over `L` is identified with
the image of the vector over `K` under the coefficient map of dual numbers
(`Lie.affineBaseChangeEquiv_naturality`), and
`CoordinateWeights.characterValue_affineMap` evaluates the character on it.
