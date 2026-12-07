# The general linear group scheme is smooth of relative dimension n²

Let \(R\) be a commutative ring and \(n\) a finite index type. The coordinate
ring `CoordinateRing n R` of the general linear group scheme
`groupScheme n R` is identified, by `determinantLocalizationEquiv`, with the
polynomial ring \(R[x_{ij}]\) in the \(|n|^2\) matrix entries localized away
from the determinant.

- `coordinateRing_isStandardSmoothOfRelativeDimension`: `CoordinateRing n R`
  is a standard smooth \(R\)-algebra of relative dimension
  \(\mathrm{card}(n \times n)\). The polynomial ring is standard smooth of
  relative dimension \(\mathrm{card}(n \times n)\)
  (`Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial`). A localization
  away from one element is standard smooth of relative dimension \(0\)
  (`Algebra.IsStandardSmoothOfRelativeDimension.localization_away`). Relative
  dimensions add under composition
  (`Algebra.IsStandardSmoothOfRelativeDimension.trans`), and the property is
  transported along the algebra isomorphism.
- `SmoothOfRelativeDimensionStatement` states that for every finite index type
  \(n\) and every commutative ring \(R\), the structure morphism of
  `groupScheme n R` is smooth of relative dimension
  \(\mathrm{card}(n \times n)\) (`AlgebraicGeometry.SmoothOfRelativeDimension`).
  `smoothOfRelativeDimensionStatement` proves it. The structure morphism is
  the spectrum of the algebra map \(R \to\) `CoordinateRing n R`. For spectra
  of ring maps, smoothness of relative dimension \(d\) is the local version of
  standard smoothness of relative dimension \(d\)
  (`HasRingHomProperty.Spec_iff`), and that local version follows from the
  global property (`RingHom.locally_of`).

The result strengthens `smoothStatement`, which gives smoothness without the
relative dimension. It supplies the hypothesis
`hsmooth : SmoothOfRelativeDimension d (GL).X.hom` taken, for example, by
`Langlands.Global.AdelicBlockEisensteinGeometry.hasSmoothHeightPairings_blockParabolic`,
`Langlands.Global.AdelicBlockEisensteinGeometry.hasSmoothLocalIwasawaFactors_blockParabolic`
and `Langlands.Automorphic.DiscreteHeckeIsolation.IsCuspidalDatumSection.isAutomorphicOn`.
