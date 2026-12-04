# The central part of the Moy–Prasad value in a unitary chart

Let `Q` be a valued unitary chart with `Q.IsMoyPrasadChart`.

- `map_lieOf_center_eq`: for a rational point `w` of the doubled root group `Q.U₂`,
  the image under `j_U` of the chart tangent with zero vector part and central part
  the vector coordinates of `w` is the intrinsic doubled-root vector
  `B.moyPrasadDoubleVectorLie a (j₂ w)`. The intrinsic vector is the image under `j₂`
  of the tangent of `Q.U₂` whose weight-`2a` coordinates are those of the root point
  of `w` (`vectorLieCoordinates_representedRootLieEquiv_symm_rootPointLieEquiv`). The
  inclusion `incl : Q.U₂ → Q.U` of the Heisenberg normal form carries this tangent to
  the chart tangent with zero vector part and the same central part, because both
  chart coordinates of the two tangents agree (`lie_ext`). The proof ends with
  `incl ≫ j_U = j₂`.
- `map_lieOf_central_eq`: if `p₀ = (0, v₀)` is central, the chart identity sends the
  coordinate point of `p₀` to `incl` of the point of `Q.U₂` with vector coordinates
  `B v₀` (`parameterPoint_of_first_eq_zero`). Hence the image of the chart tangent
  `(0, B v₀)` is the intrinsic doubled-root vector of the coordinate point of `p₀`.
