# Compact Hausdorff complex points of the Harris CM levels

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, p. 91, state that for a sufficiently small level `U` the moduli
problem is represented by a smooth projective scheme `X_U`. On p. 92 they
describe its complex points as a disjoint union of copies of
`G(ℚ) \ (G(A^∞)/U × 𝔥)`. In the Library this description is the structure
`CMHarrisComplexUniformization`. It identifies the complex points of the
geometric level, with their scheme point topology, with `u.index × Sh_U(ℂ)`,
where `u.index` is discrete and nonempty and
`Sh_U(ℂ) = cmHarrisComplexPoints D C U`.

`CMHarrisComplexUniformization.compactHausdorff u U` states that
`cmHarrisComplexPoints D C U` is compact and Hausdorff. Its hypotheses are
the inputs of the geometric tower (`preservation`, …, `htor`, the
representability witness `q`) and a uniformization `u`.

The proof proceeds as follows.

- The geometric level is H-projective over the algebraic closure
  (`cmGeometricOverTower_projective`). Its complex points are therefore
  compact (`compactSpace_schemePointTopology_of_isHProjective`) and Hausdorff
  (`t2Space_schemePointTopology`, using properness).
- Fix an index `a`. Projection to the second factor of `u.homeomorph U` is a
  continuous surjection onto `Sh_U(ℂ)`, so `Sh_U(ℂ)` is compact.
- The inclusion `x ↦ (u.homeomorph U).symm (a, x)` is a continuous injection
  into a Hausdorff space, so `Sh_U(ℂ)` is Hausdorff.
