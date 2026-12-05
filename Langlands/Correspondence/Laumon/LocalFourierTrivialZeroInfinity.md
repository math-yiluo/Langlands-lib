# The local Fourier transform `F^(0,∞')` of the trivial character

## Statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic and `ψ ≠ 1` an
additive character of `k`. The main theorem
`localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic` takes the hypothesis
`LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1)). Under it, the
degree-one nearby stalk defining `F^(0,∞')(𝟙)` of the trivial line, with its action
`localFourierNearbyStalkAction ℓ ψ .zeroInfinity (localFourierInput ℓ
(ProEtale.LisseSheaf.unit ℓ))`, is equivariantly isomorphic (`IsEquivariantlyIsomorphic`)
to `endGenericStalkAction k ℓ .dualInfinity (lisseComplex ℓ (puncturedEnd k
.dualInfinity) (ProEtale.LisseSheaf.unit ℓ)).obj`. That is the generic stalk of the
constant line on the punctured trait at `∞'` with its arithmetic action. This is the
first trivial-line clause of `LocalFourierTameNearbyCharacterStatement`, in exactly the
form stated there. The theorem is a reduction: it proves the equivariant identification
from `LocalFourierChartComparisonStatement` and does not prove that statement.

## Contents

- `puncturedEndToTrait_dualInfinity_comp_infiniteFourierTargetTrait`: the punctured
  trait at `∞'` followed by the trait at `∞'` in the dual projective line equals
  `puncturedEndToLine k .dualInfinity` followed by the affine chart
  `(fourierDualChart k).left`.
- Instances `boundedConstructibleFourierKernelTensorCommShift` and
  `boundedConstructibleArithmeticFourierCommShift`: tensoring with the arithmetic
  Fourier kernel, and the bounded constructible arithmetic Fourier transform
  `boundedConstructibleArithmeticFourier k ℓ ψ`, commute with the shifts.
- `infiniteFourierTargetPuncturedIso ℓ ψ K`: for every `K`, the pullback to the punctured
  trait at `∞'` of `infiniteFourierTargetComplex ℓ ψ K` (the pullback of the
  compactified transform to the trait at `∞'`) is the pullback of the arithmetic
  Fourier transform of `K` along `puncturedEndToLine k .dualInfinity`.
- `lisseUnitUpperStarIso ℓ g`: the pullback of the constant lisse sheaf along `g` is
  the constant lisse sheaf.
- `unitOriginRepresentative ℓ`: `zeroExtendedShift k ℓ 𝟙`, the shifted extension by zero
  `j_!𝟙[1]` of the constant lisse line from `𝔾_m`, is a `LocalFourierRepresentative` of
  the trivial line at `(0,∞')`.
- `isZero_globalStalk_infinityInfinity_unit`: under the chart comparison and for
  `ψ ≠ 1`, the degree `-1` global vanishing stalk of `j_!𝟙[1]` at `(∞, ∞')` is zero.
- `localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic_of_targetIso`: the
  conclusion of the main theorem, given an isomorphism from the pullback of
  `infiniteFourierTargetComplex ℓ ψ (j_!𝟙[1])` to the punctured trait at `∞'` to `𝟙[1]`.
- `zeroExtendedLisseUnitObjIso`: the underlying complex of the extension by zero of the
  constant lisse line from an open `U` is the derived extension by zero of the unit.
- `unitExtensionFourierPuncturedIso ℓ ψ hψ`: the pullback along
  `puncturedEndToLine k .dualInfinity` of the transform of `J𝟙[1]` is `𝟙[1]`. Here
  `J = boundedConstructibleLowerShriek ℓ (fourierPuncturedInclusion k)`.
- `zeroExtendedShiftUnitIso ℓ`: `zeroExtendedShift k ℓ 𝟙 ≅ (J𝟙)[1]`.
- `unitTargetPuncturedIso ℓ ψ hψ`: the isomorphism required by the reduction above.
- `localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic`: the main theorem.

## Proofs

**The reduction.** `localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic_of_targetIso`
applies `localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative`
(module `LocalFourierZeroInfinityTransfer`) to `K = j_!𝟙[1]`, the representative
`unitOriginRepresentative`, the lissity of its cohomology on `𝔾_m`
(`isAdicLisseSheaf_zeroExtendedShift`), and the vanishing at `(∞, ∞')`. This identifies
the nearby stalk with `infiniteFourierTargetNearbyStalkAction ℓ ψ K`. The target nearby
cycles are `chartNearbyCycles` of `infiniteFourierTargetComplex ℓ ψ K` on the identity
chart, read at `endClosedPoint k`. This is recorded by
`rationalStalk_isEquivariantlyIsomorphic_congr` (module
`LocalFourierKummerInfinityZero`). `nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction`
(module `NearbyGenericStalk`) then identifies this action with the generic stalk action of
`C` whenever the pullback of the target complex to the punctured trait is `C[1]`.

**The representative and the vanishing at `(∞, ∞')`.** `unitOriginRepresentative`
composes `zeroExtendedShift_originTraitIso` with the isomorphism induced on inputs
(`localFourierInputIso`) by `lisseUnitUpperStarIso`. `lisseUnitUpperStarIso` is the
preimage in the full subcategory of lisse sheaves of `adicUpperStarUnitIso`.
`isZero_globalStalk_infinityInfinity_unit` takes the isomorphism of
`nonempty_localFourierGlobalStalkIso_of_chartComparison` at `(∞,∞')` for the
representative `zeroExtendedShiftInfinityRepresentative` (again with
`lisseUnitUpperStarIso`). It concludes from `isZero_localFourierInfinityInfinity_unit`
and the proved stationary phase `fourierInfinityStationaryPhase`.

**The shift instances.** The bounded constructible tensor product with a fixed object
commutes with the shifts through the ambient derived category
(`DerivedCategory.commShiftTensorRight` and `ObjectProperty.commShiftTensorRight`). The
transform is the composite of the pullback along the first projection, this tensor
product, the compactly supported pushforward along the second projection
(`boundedConstructibleLowerShriekOfCompactification` for the compactification of the
projection) and the shift `[1]`, each of which commutes with the shifts.

**The restriction of the target complex.** `infiniteFourierTargetPuncturedIso` composes
the pullback comparisons for the equation
`puncturedEndToTrait_dualInfinity_comp_infiniteFourierTargetTrait` with the restriction
of the compactified transform to the affine chart. That restriction is
`boundedConstructibleUpperStarCompatibility` followed by
`extendedFourierKernelRestrictionIso`, as in `infiniteFourierGenericRestrictionIso`. The
equation itself is `puncturedEndToTrait_comp_endTraitToProjectiveLine_infinity`
rewritten with the factorisation of `puncturedEndToGm`.

**The trivial line at `∞'`.** `zeroExtendedShiftUnitIso` is the preimage in `Dᵇc` of an
ambient isomorphism. That isomorphism commutes the inclusion with the shift and uses
`zeroExtendedLisseUnitObjIso` (from
`boundedConstructibleOpenImmersionLowerShriekCompatibility` and `lisseComplexUnitIso`). It
then passes from the open-immersion extension by zero to the compactified one
(`mateOpenTrivialLowerShriek`) and to `J` (the compatibility isomorphisms of
`boundedConstructibleLowerShriek`).

`unitExtensionFourierPuncturedIso` factors `puncturedEndToLine k .dualInfinity` through
`𝔾_m`. It commutes the transform and the restriction to `𝔾_m` with the shift and applies
the Library's `arithmeticFourier_zeroExtendedUnit_puncturedIso`: the transform of `J𝟙`
restricts to `𝟙` on `𝔾_m`, for `ψ ≠ 1`. It then pulls the unit back to the punctured trait
(the monoidal unit isomorphism of the derived pullback) and identifies it with the complex
of the constant lisse line (`lisseComplexUnitIso`). `unitTargetPuncturedIso` composes
`infiniteFourierTargetPuncturedIso`, the transform of `zeroExtendedShiftUnitIso` and
`unitExtensionFourierPuncturedIso`.

## Source

Laumon (1987), Proposition (2.5.3.1)(i), printed p. 165, states
`F^(0,∞')(𝟙) ≅ 𝟙`. Its proof, printed p. 166, uses that the restriction to the
punctured trait at `∞'` of the Fourier transform of `j_!` of the constant sheaf is
constant. This follows from the open–closed localization triangle of the constant sheaf
and the two cases of (1.2.3.1), printed p. 144: the transform of the constant sheaf is
supported at the origin, so it vanishes on the punctured target, and the transform of the
punctual sheaf at the origin is the shifted constant sheaf. The Library's
`arithmeticFourier_zeroExtendedUnit_puncturedIso` carries out this computation. Laumon
reads `F^(0,∞')` off that restriction through
the stationary phase (2.3.3.1)(iii), printed p. 161, and Lemme (2.4.2.1), printed p. 162.
There the term at `(∞, ∞')` vanishes by (2.4.2.1)(iii) and the vanishing of `F^(∞,∞')` on
the trivial line. This module follows that route with the arithmetic actions for the
input `j_!𝟙[1]`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
