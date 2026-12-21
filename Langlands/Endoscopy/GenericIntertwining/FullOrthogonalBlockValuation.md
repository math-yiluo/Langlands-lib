# Block valuations of the standard Levi subgroups of the full even orthogonal group

Module `Langlands.Endoscopy.GenericIntertwining.FullOrthogonalBlockValuation`.

## Setting

`F` is a p-adic field, `m : ℕ` and `d ∈ Fˣ`. The group `ClassicalTits.Even.fullPoints m d`
is the full isometry group `O_{2m+2}(F)` of the quadratic form of discriminant `d`, as a
subgroup of `GL_{2m+2}(F)` (module `Langlands.Endoscopy.Classical.TitsEvenFull`). For a
standard flag `s`, put `t = stableFlag s`: this erases the wing of `s` when its last cut
is `m`. The standard Levi subgroup `fullM s` of `fullParabolic hf F s` consists of the
isometries `g` such that `basis t⁻¹ g basis t` lies in the block Levi subgroup of the label
shape `shape (SplitBC.cutLabel .sp (cells t))`. Here `hf` is a proof of
`FullParabolicStatement`, which only certifies that `fullP s`, `fullM s` and `fullN s`
form a parabolic decomposition.

## Definition

`fullOrthogonalBlockValuation hf F s : (fullParabolic hf F s).M →* Multiplicative (Fin ℓ → ℤ)`,
with `ℓ` the number of blocks of that shape, sends `g` to the vector
`(ord_F det (basis t⁻¹ g basis t)_i)_i` of normalized orders of the determinants of the
diagonal blocks. It is `BlockValuation.ofComap` (module
`Langlands.Endoscopy.GenericIntertwining.BlockValuation`) for the shape of `t`, the
normalized order `(PadicField.canonicalTopologicalData F).ordUnits` and the map
`g ↦ basis t⁻¹ g basis t` on `fullPoints m d`. The domain `fullM s` is by definition the
preimage of the block Levi subgroup under this map, so no comparison is needed.

## Notes

- This is the map `H_M` of Harish-Chandra in block coordinates, as for the connected
  models in `BlockValuation`: an unramified character `∏_i |det m_i|^{s_i}` of `M` is
  `g ↦ q^{-∑ s_i H(g)_i}` (module `Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist`).
- The blocks are all blocks of the self-dual shape: each general linear block `i`, its
  dual block `i'`, and the middle block if the shape has one. The middle block of an
  element of `fullM s` is an isometry of the nondegenerate form restricted to the middle
  coordinates, so its determinant is `±1` and its coordinate is `0`. Both signs occur when
  `t` has no wing, since `fullM s` then contains the reflection `ε` of matrix
  `ClassicalTits.Even.epsilonMatrix m`. The determinant of a dual block is the inverse of
  the determinant of its general linear block, so its coordinate is the negative.
- On the elements of `fullM s` of determinant `1`, the map has the same formula as
  `evenOrthogonalBlockValuation F t` on the standard Levi subgroup of `t` in
  `EvenOrthogonal.MatrixModel.points m d` (`SO_{2m+2}`).
