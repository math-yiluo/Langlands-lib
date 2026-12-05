# Dynamic target charts of the actual Weyl comparison at literal twists

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, VI.4.1(ii), printed pp. 312–313 (`waldspurger-2003-plancherel`),
the vectors entering the intertwining terms near a point of an orbit are read
in coordinates attached to one fixed representative, where they depend
smoothly on the parameter. This module records two consequences of the
compact-chart description of the actual Weyl comparison
(`RationalSemistandardWeylSectionRealization`) in that form.

## Setting

The setting is that of `RationalSemistandardWeylSectionRealization`.
`m`, `m'` are Levi models of semistandard indices `p`, `q`, `d`, `d'` compact
data, and `n` a compact lift of a Weyl transporter. `π` is an irreducible
admissible representation of the Levi of `p`, `r`, `r'` are cocharacter
presentations, and `D` is a normalization of the base inducing object. `Bg` is
the conjugated base inducing object and `P₁` the target parabolic presentation.
`U` is a certified actual comparison of the base inducing object, and
`baseCompactComparison` its value in the dynamic compact charts. `c` is the
coordinate change from source to target torus coordinates and `zS` the
dynamic source parameter of a target coordinate. `Az w` is the literal twist
of `π` by the torus coordinate `w`.

## Statements

- `finiteSmooth_baseCompactComparison`: for a smooth orbit section `v`, the
  family

  ```text
  z ↦ baseCompactComparison (zS z) (sourceChartEquiv (compact restriction of v at c⁻¹ z))
  ```

  is a finite smooth family (`finiteSmoothFamilies`) in the target
  coordinate. The compact restriction of a smooth section is finite smooth by
  definition of `smoothOrbitSections`. Finite smoothness is preserved by the
  monomial coordinate change `c` (`mem_finiteSmoothFamilies_conjugateUnitaryCoordinates_iff`)
  and by the fixed equivalence `sourceChartEquiv`
  (`mem_finiteSmoothFamilies_linearEquiv_iff`). Finally the base comparison
  preserves finite smooth families (`baseCompactComparison_finiteSmoothFamilies_iff`,
  module `RationalSemistandardWeylSectionSmoothness`).

- `targetCompact_actualFamily`: let `T` be an actual comparison family and `x`
  a vector of the fiber of `Az (c⁻¹ z)`. The target compact picture of `T x`
  (the parameter transport `transportAt z` followed by `targetCompactAt z`) is

  ```text
  targetChartEquiv (baseCompactComparison (zS z) (sourceChartEquiv (compact restriction of x))).
  ```

  Proof: `targetCompactAt_comparison` (module
  `RationalSemistandardWeylSectionTargetDynamic`) is the premise of
  `actualFamily_compactFibers`, which computes the inverse of
  `targetChartEquiv` on the target compact picture of `T x` through the base
  comparison. Applying `targetChartEquiv` gives the identity.

- `finiteSmooth_targetCompact`: for an actual comparison family `T` and a
  smooth orbit section `v`, the family

  ```text
  z ↦ targetCompactAt z (transportAt z (T (Az (c⁻¹ z)) (v (Az (c⁻¹ z)))))
  ```

  is a finite smooth family of the target compact picture. By
  `targetCompact_actualFamily` it is the image of the family of
  `finiteSmooth_baseCompactComparison` under the fixed linear map
  `targetChartEquiv`, and finite smooth families are stable under linear maps
  (`mem_finiteSmoothFamilies_linearMap`). The statement holds for every
  certified actual comparison `U` of the base inducing object, which is a
  hypothesis of the theorem.
