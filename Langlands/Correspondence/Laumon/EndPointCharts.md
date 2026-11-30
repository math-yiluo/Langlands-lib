# The punctured ends map to `𝔾_m ⊆ ℙ¹` through the end traits

The module `Langlands.Correspondence.Laumon.EndPointCharts` compares the two ways the punctured end
trait `Spec (endField κ)` maps to `ℙ¹` at the ends `0` and `∞`.

- `specMap_comp_isoSpecPolynomial_inv`: a ring map `φ : κ[X] → R` gives the point
  `AffineSpace.homOfVector (Spec (φ ∘ C)) (X ↦ φ X)` of the affine line (`AffineSpace.hom_ext`).
- `puncturedEndToTrait_comp_endTraitToChart_zero`: at `0` the punctured end trait followed by the
  chart map of the end trait is `puncturedEndToLine κ .zero` (both are `x ↦ t`).
- `puncturedEndToTrait_comp_endTraitToProjectiveLine_zero`,
  `puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity`: the punctured end trait followed by
  `endTraitToProjectiveLine κ e` is `puncturedEndToGm κ e ≫ (gmOpen κ).ι ≫ affineChart`. At `∞` the
  end trait maps through the chart at infinity with coordinate `z = t`, and the point `z = t` is the
  point `x = t⁻¹` of the affine chart (`ProjectiveLine.homOfVector_comp_affineChart_eq` with the
  unit `t⁻¹`).
- `isOpenImmersion_infinityChart`, `infinityChart_eq`: the Library's chart at infinity is
  weil-conjectures's `ProjectiveLine.infinityChart` (by definition) and an open immersion.
