# The local Fourier transform `F^(0,∞')` of a Kummer character

## Statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic, `ψ ≠ 1` an
additive character of `k`, and `χ ≠ 1` a character of `ZMod n` (for `n` with a
primitive `n`-th root of unity `ζ₀` in `k`), giving the Kummer sheaves `K_χ`. The main
theorem `localFourierKummerZeroInfinity_isEquivariantlyIsomorphic` takes the hypothesis
`LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1)). Under it, the
degree-one nearby stalk defining `F^(0,∞')(K_χ(t))`, with its action
`localFourierNearbyStalkAction ℓ ψ .zeroInfinity (localFourierInput ℓ (endKummerSheaf k
ℓ n hζ₀ .zero χ))`, is equivariantly isomorphic (`IsEquivariantlyIsomorphic`) to
`endGenericStalkAction k ℓ .dualInfinity (endKummerGaussComplex k ℓ n hζ₀ .dualInfinity
χ χ ψ)`. That is the generic stalk of `K_χ(t') ⊗ G(χ, ψ)` on the punctured trait at `∞'`
with its arithmetic action. This is the first Kummer clause of
`LocalFourierTameNearbyCharacterStatement`, in exactly the form stated there. The theorem
is a reduction: it proves the equivariant identification from
`LocalFourierChartComparisonStatement` and does not prove that statement.

## Contents

- `kummerLisseComplexIso`: the complex of the Kummer lisse line `kummerLisseSheaf k ℓ n
  hζ₀ χ` on `𝔾_m` is the Kummer line `kummerLine k ℓ n hζ₀ χ` in degree zero.
- `lisseComplexPuncturedEndIso`: pulling the complex of a lisse sheaf on `𝔾_m` back to a
  punctured end gives the complex of the pulled-back lisse sheaf.
- `kummerEndInputIso`: the input complex of the restriction of the Kummer lisse line to
  the punctured trait at an end `e` is the complex of `endKummerSheaf k ℓ n hζ₀ e
  (χ ^ e.coordinateExponent)`, the Kummer sheaf in the uniformizer at `e`.
- `kummerOriginRepresentative`: `j_!K_χ[1]` (`zeroExtendedShift k ℓ (kummerLisseSheaf k ℓ
  n hζ₀ χ)`) is a `LocalFourierRepresentative` of `K_χ(t)` at `(0,∞')`.
- `kummerInfinityInfinityRepresentative`: `j_!K_χ[1]` is a representative of `K_{χ⁻¹}(t)`
  at `(∞,∞')`, because the uniformizer at `∞` is `1/x`.
- `isZero_globalStalk_infinityInfinity_kummer`: under the chart comparison, for `χ ≠ 1` and
  `ψ ≠ 1`, the degree `-1` global vanishing stalk of `j_!K_χ[1]` at `(∞, ∞')` is zero.
- `zeroExtendedLisseObjIsoOfIso`: the underlying complex of the extension by zero of a
  lisse sheaf from an open `U` is the derived extension by zero of any complex isomorphic
  to its complex.
- `zeroExtendedShiftKummerIso`: `zeroExtendedShift k ℓ (kummerLisseSheaf k ℓ n hζ₀ χ)` is
  isomorphic to `kummerExtensionShift k ℓ n hζ₀ χ` (module
  `LocalFourierKummerInfinityZero`), the shifted compactified extension by zero of the
  Kummer line.
- `kummerTargetPuncturedIso`: for `χ ≠ 1`, the pullback to the punctured trait at `∞'` of
  `infiniteFourierTargetComplex ℓ ψ (j_!K_χ[1])` is `(K_χ(t') ⊗ G(χ, ψ))[1]`.
- `localFourierKummerZeroInfinity_isEquivariantlyIsomorphic`: the main theorem.

## Proofs

`kummerLisseComplexIso` applies the degree-zero single functor to the counit of the
equivalence `ProEtale.adicSheafEquivCondensedMod`, by which `kummerLisseSheaf` is
defined. `lisseComplexPuncturedEndIso` is `leftDerivedUpperStarSingleIso` followed by
`adicUpperStarCompCondensedModIso`. `kummerEndInputIso` composes the inverse of
`lisseComplexPuncturedEndIso`, the pullback of `kummerLisseComplexIso`, and
`endCoordinateKummerPullbackIso`.

`kummerOriginRepresentative` composes `zeroExtendedShift_originTraitIso` with
`kummerEndInputIso` at `0`, where the exponent of the coordinate is `1`.
`kummerInfinityInfinityRepresentative` composes `zeroExtendedShift_puncturedInfinityIso`
with `kummerEndInputIso` at `∞`, where the exponent is `-1`.
`isZero_globalStalk_infinityInfinity_kummer` takes the isomorphism of
`nonempty_localFourierGlobalStalkIso_of_chartComparison` at `(∞,∞')` for the second
representative. It concludes from `isZero_localFourierInfinityInfinity_kummer` for `χ⁻¹`,
whose hypothesis `TameFourierInfinityNearbyVanishingStatement` is the Library's
`tameFourierInfinityNearbyVanishing`.

`zeroExtendedShiftKummerIso` is the preimage in `Dᵇc` of an ambient isomorphism. That
isomorphism commutes the inclusion with the shift, applies
`zeroExtendedLisseObjIsoOfIso` with `kummerLisseComplexIso`, passes from the open-immersion extension by zero to the
compactified one (`mateOpenTrivialLowerShriek`), and then to
`boundedConstructibleLowerShriek` (its compatibility isomorphisms, as in
`kummerExtensionShiftObjIso`). `kummerTargetPuncturedIso` composes
`infiniteFourierTargetPuncturedIso` (module `LocalFourierTrivialZeroInfinity`) with the
transform of `zeroExtendedShiftKummerIso`. It then passes to the ambient transform of the
compactified extension by zero (`boundedConstructibleArithmeticFourierCompatibility` and
`kummerExtensionShiftObjIso`) and applies the Library's restriction of the Kummer Fourier
formula to the punctured end at `∞'` (`arithmeticKummerFourierEndIso`). That restriction
gives the character `χ⁻¹ ^ (-1) = χ` in the uniformizer at `∞'`.

The main theorem applies
`localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative` (module
`LocalFourierZeroInfinityTransfer`) to `j_!K_χ[1]`, with `kummerOriginRepresentative`, the
lissity of its cohomology on `𝔾_m` (`isAdicLisseSheaf_zeroExtendedShift`) and the
vanishing at `(∞, ∞')`. It identifies the target nearby cycles with `chartNearbyCycles` on
the identity chart at `endClosedPoint k` (`rationalStalk_isEquivariantlyIsomorphic_congr`,
module `LocalFourierKummerInfinityZero`). It concludes with
`nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction` (module
`NearbyGenericStalk`) for `kummerTargetPuncturedIso`.

## Source

Laumon (1987), Proposition (2.5.3.1)(ii), printed p. 165, states
`F^(0,∞')(K_χ(t)) ≅ K_χ(t') ⊗ G(χ, ψ)` for a nontrivial Kummer character `χ`. Its proof,
printed p. 166, uses the Fourier transform of `j_!` of a Kummer sheaf, a Kummer sheaf of
the inverse character tensored with a Gauss sum ((1.2.3.1) and (1.4.3.2)(iii)). It reads
`F^(0,∞')` off its restriction to the punctured trait at `∞'` through the stationary phase
(2.3.3.1)(iii), printed p. 161, and Lemme (2.4.2.1), printed p. 162. There the term at
`(∞, ∞')` vanishes by (2.4.2.1)(iii) and the vanishing of `F^(∞,∞')` on tame characters.
This module follows that route with the arithmetic actions for the input `j_!K_χ[1]`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
