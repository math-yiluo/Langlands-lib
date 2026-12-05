# Complex charts of the representing schemes

Fix an embedding `φ : F̄ → ℂ` and a small level `V`, and let `X_V` be the
representing scheme of the Harris CM moduli problem over the CM field `F`.

- `complexLevelScheme V` is the base change `X_V ×_F ℂ` along the embedding
  of `F` through `φ`, as a scheme over `Spec ℂ`. `complexLevelPointHomeomorph`
  identifies the geometric complex points of `X_V` (with the scheme point
  topology `cmHarrisSchemeComplexTopology`) with the complex points of the base
  change (with `rationalSchemeTopology`); `overHomeomorph_complexLevelPointHomeomorph_symm`
  computes the resulting morphism to `X_V`.
- For an open subscheme `U` of the base change (locally Noetherian),
  `complexChartBase V U` is `U` regarded as a componentwise admissible CM base
  over `F` (it has relative dual schemes by `componentwiseAdmissibleCMBase_of_relativeDual`),
  `complexChartMap` is its projection to the representing base, and
  `complexChartArrow` is the arrow from the complex field test given by a
  complex point of `U`. `overHomeomorph_complexChart` shows that the complex
  point of `X_V` attached to a complex point of `U` factors through these.
- `isOpenEmbedding_complexChartPoints`: an open immersion into the base change
  gives an open embedding of complex points into the geometric complex points.
- For a component `c` of `U`, `chartFamilyBase V U c` is the component as a
  scheme over `ℂ`, `chartFamilyInclusion` its inclusion into the base change
  (an open immersion), and `chartFamilyArrow` the field-test arrow of a complex
  point of the component. `chartPoint_comp_componentι` and
  `chartPoint_chartFamilyArrow` identify the chart point of such an arrow with
  the original point, and `overHomeomorph_chartFamily` factors the attached
  complex point of `X_V`.

These charts are used to study the period comparison locally on the complex
points, where the universal family restricts to a family over a connected
smooth affine complex base.
