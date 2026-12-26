# Presentations of the weight representations of archimedean classical parameters

The structure `ArchimedeanClassical.Parameter` of
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical` carries weight
representations `J.V β : ArchimedeanLift.Continuous G`, continuous finite-dimensional
representations on carriers in `Type`
(`FiniteRepresentation.ContinuousObjects.{0,0} G`). The statement
`ArchimedeanClassicalStatement` takes complex or real presentations of all of them
as data. This module supplies such presentations from the existence theorems of
`Langlands.LocalFactor.ArchimedeanPresentationExistence`:

- `Parameter.complexPresentations`: for a parameter of `ComplexWeil` whose weight
  representations all act by semisimple operators, a chosen
  `ComplexPresentation (J.V β)` for every weight `β`, namely
  `ComplexPresentation.ofIsSemisimple`.
- `Parameter.realPresentations`: for a parameter of `RealWeil` on whose weight
  representations the complex Weil group (through `RealWeil.ofComplex`) acts by
  semisimple operators, a chosen `RealPresentation (J.V β)` for every `β`, namely
  `RealPresentation.ofIsSemisimple`.
- `Parameter.complexPresentationsOfCompact` and
  `Parameter.realPresentationsOfCompact`: the same when every weight representation
  has relatively compact image (`FiniteRepresentation.HasRelativelyCompactImage`),
  which implies semisimplicity by `isSemisimple_of_hasRelativelyCompactImage`.

Each definition applies the corresponding existence result to every weight
separately; nothing else about the parameter is used. The provenance is that of the
existence module: derived from semisimplicity, with block types as in J. Tate,
*Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), (2.2.2).
