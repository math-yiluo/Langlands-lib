# Open patches of the actual Harris double quotient

Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), §III.1, printed p. 92, describe the complex level as a double quotient of the
product of the archimedean domain and the finite-adelic points. This module describes
the part of that product lying over one component. Write `Kf` for the level subgroup
`(CompactOpenLevel.inverseOpposite U.obj).subgroup`, `ι` for the finite-adelic diagonal
`finiteAdelicDiagonal` of the rational similitudes, and `X₁` for the norm-one domain.

`cmHarrisRationalComponentEquiv` identifies the rational component group
`cmHarrisRationalComponentGroup` with the lattice `cmHarrisComponentLattice` through
`cmHarrisRealComponentMap`. The map is injective by `cmHarrisRealComponentMap_injective`
and its range is the lattice by definition.

`cmHarrisComponentSlice_relation` treats a rational element `γ` that stabilizes the
finite-adelic coset `g Kf` and carries the point of the slice `t • X₁` at `x` to the
point at `y`. Its real multiplier is positive by
`harris_multiplier_pos_of_smul_slice`. Its rational multiplier is therefore one by
`cmHarris_component_multiplier_eq_one`. Its image in the lattice carries `x` to `y`,
because the real component map is conjugation by `t⁻¹`.

For a rational element `γ`, the patch `cmHarrisComponentPatch` sends a point `x` of the
norm-one domain and an element `k` of the level `Kf` to
`(γ • t • x, ι(γ) g k)` in the product. It is continuous and open
(`continuous_cmHarrisComponentPatch`, `isOpenMap_cmHarrisComponentPatch`). Openness
uses `isOpenMap_harrisUnitaryDomainInclusion` and openness of `Kf`.

The double-quotient relation `LevelSpace.mk_eq_mk` gives the remaining lemmas.

- `cmHarrisComplexProjection_componentPatch`: the class of a patch point is the
  component point of its first coordinate.
- `exists_cmHarrisComponentPatch`: every representative of such a class lies in some
  patch.
- `cmHarrisComponentPatch_overlap`: on an overlap of the patches labelled `γ` and `δ`,
  the lattice element with rational lift `δ⁻¹ γ` relates the coordinates.
- `cmHarrisComponentPatch_translate`: multiplying the label by `δ` on the left and the
  level coordinate by `k` on the right applies the double-quotient relation with
  `(δ, k)`.
