# Points of schemes over a discrete valuation ring that are generic in their fibre

The module `Langlands.AbelianScheme.TranslationExtension.Fibres` treats the points that
every fibrewise dense open subset must contain, for schemes over the spectrum of a
discrete valuation ring `R`.

- `eq_of_mem_fibreGenericPoints`: a point in `Langlands.AlgebraicGeometry.fibreGenericPoints p`
  has no proper generization in its fibre.
- `IsGood p x` (for `p : T ⟶ Spec R`): `x` lies over the generic point of `Spec R`, or
  has no proper generization in its fibre (so `x` is a generic point of an irreducible
  component of the closed fibre).
- `exists_isGood_specializes`: every point is a specialization of a good point in the
  same fibre; hence `fibreGenerizationDense_of_isGood`: a subset containing every good
  point is dense in every fibre in the sense of
  `Langlands.AlgebraicGeometry.FibreGenerizationDense`.
- `isGood_mem_of_components`: an open subset which contains the generic fibre and meets
  every irreducible component of the closed fibre (the domain conditions of
  `Langlands.AbelianScheme.WeakNeronMappingProperty` and of
  `Langlands.AbelianScheme.TranslationExtensionProperty`) contains every good point. A
  good point of the closed fibre is the generic point of the closure of its irreducible
  component, and the open subset contains a point of that component, which the good
  point specializes to.
- `isGood_of_isGood_ι` and `isGood_ι_of_isGood`: goodness is the same in an open
  subscheme and in the ambient scheme.
- `isGood_map_of_flat`: a flat morphism over `Spec R` maps good points to good points,
  because flat morphisms lift generizations (`AlgebraicGeometry.Flat.generalizingMap`).
