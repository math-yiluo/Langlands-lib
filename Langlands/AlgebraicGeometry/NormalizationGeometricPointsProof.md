# Geometric points of ordinary and equivariant normalization spaces

`Langlands.AlgebraicGeometry.normalizationGeometricPoints` proves
`NormalizationGeometricPointsStatement`. The proof works one geometric
parameter $a : \operatorname{Spec} K \to A$ at a time. Write $X=Y_a$ and
$q:X\to\operatorname{Spec} K$ for the fibre and its structure map. Only
this $q$ needs to satisfy `IsReducedCurveFamily` for the comparison at $a$.

## Normalization over a geometric parameter

The map from the spectrum of the residue field of the unique point of
$\operatorname{Spec} K$ is an isomorphism. Pulling it back along $q$
identifies the residue-field fibre with $X$. Thus $X$ is reduced and has
dimension at most one. Projectivity makes $q$ proper, so $X$ is Noetherian.

For a proper birational morphism $\xi:Z\to X$, `denseOpen` uses
`exists_dense_open_isIso_morphismRestrict_of_isBirational` to find a dense
open $U$ of $X$ over which $\xi$ is an isomorphism. The open contains every
component generic point. Birationality therefore puts all component generic
points of $Z$ in $V=\xi^{-1}(U)$, proving that $V$ is dense too.

* `existsNormalization` takes `X.stacksNormalization`. Finite type over a
  field implies the Nagata property, so `Scheme.isFinite_normalization`
  gives finiteness. The source is normal and the map is birational since
  $X$ is reduced. Quasi-finiteness bounds the dimension of the source by
  that of $X$. Its integrally closed local domains are then regular by
  `IsRegular.of_isIntegrallyClosed_stalk`. This includes the case of
  dimension zero, so isolated points cause no problem. Since $K$ is
  perfect, `smooth_of_isRegular` gives smoothness over $K$. Properness
  follows by finiteness and composition. The open above stays dense on
  the residue-field fibre by the initial isomorphism.
* `finiteAndNormal` starts with any simultaneous normalization. Smoothness
  over the field gives regularity of $Z$ and hence normality. By
  `topologicalKrullDim_le_of_dense` for schemes of finite type over a field,
  $\dim Z\leq\dim V=\dim U\leq 1$. The dense open $V$ thus has finite
  complement. Fibres over $U$ are finite by the isomorphism there, and
  every other fibre lies in this finite complement. This gives local
  quasi-finiteness, which together with properness gives finiteness.
  The two density conclusions above complete `IsCurveNormalization`.

## Comparison and equivariance

Given two such normalizations $\xi:Z\to X$ and $\xi':Z'\to X$ and an
isomorphism $b:X\simeq X$, `uniqueLift` proves there is a unique map
$f:Z\to Z'$ with $\xi' f=b\xi$. Indeed, the finite birational map from the
normal scheme $Z'$ identifies it over $X$ with `X.normalizationScheme` by
`Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational`.
The map $b\xi$ preserves component generic points, so
`Scheme.existsUnique_lift_normalization` applies. Lifting $b^{-1}$ gives
the inverse of $f$ by uniqueness for the identity. Taking $b$ to be the
identity gives the ordinary comparison.

`twistedComparison` pulls an automorphism of $Y$ over $A$ back along $a$.
The two projections of $X$ express the lifting equation as compatibility
with the map to $Y$ and commutation with the structure maps to
$\operatorname{Spec} K$. Applied to a single normalization this yields a
unique lifting automorphism over the field. `liftAction` chooses the lifts
of the group elements and proves the identity and multiplication laws by
uniqueness. For an isomorphism over $X$ of two equivariant objects, the two
composites in the equivariance equation lift the same automorphism between
the two normalizations. `intertwines` concludes that they agree.

## Universal families

Fix a normalization over $a$. Universality gives a unique pair consisting
of a point of the representing scheme and a cartesian map upstairs.
For any other point above $a$, pull the universal object back to that point
and compare it with the fixed object. Precomposition with the comparison
isomorphism preserves cartesianness by pasting pullback squares. In the
equivariant case it also preserves equivariance by `intertwines`. The pair
so obtained equals the original pair by uniqueness, so their base points
agree. This proves that each geometric parameter has exactly one lift for
either kind of universal family. The conclusion assumes the given universal
property and makes no assertion of representability.
