# Pole data of the two operators of an irreducible unitary common-Levi pair

This module packages the pole data used in Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, VI.4.1(ii),
printed p. 312 (`waldspurger-2003-plancherel`). It concerns an irreducible
unitary representation `Y` of a common Levi `M(F)` and the compact standard
integrals between two parabolics `P(ψ)`, `P(ψ')` with that Levi. The output
is a pole presentation of each integral with circle roots, one product `Q`
of unitary root factors clearing both, and a presentation `n / d` of the
inverse round-trip scalar with `Q² ∣ n` and `d` free of unitary zeros. The
analytic input is the clearing theorem of `DynamicCommonLeviPairPoleClearing`.

## A unitary pole presentation of a full-domain continuation

`nonempty_polePresentation`: let `Y` be irreducible and admissible and `p` a
continuation of the compact integral from `P(ψ)` to `P(ψ')` on its full
convergence domain. Let `D` be a nonempty open subset of that domain. Then
`p` has a `RationalOperatorPolePresentation`. The denominator of such a
presentation factors into unitary basis-coordinate roots and a remainder
free of unitary zeros. The two presentations satisfy a global cross identity.

The proof takes a split component of the parameter scheme
(`splitComponentStatement`) and applies
`pairContinuationWithPolesOfOpenSubset` on `D`. This gives a continuation `P`
on `D` with a pole presentation. On `D` both `p` and `P` clear the same
integral, so `P.den · p.num = p.den · P.num` there. The identity extends to all
parameters (`rationalUnramifiedOperator_eq_of_eqOn_isOpen`). Combine it with
the cross identity of the presentation of `P` and cancel the factor `P.den`,
whose nonzero set is dense (`polynomial_eq_of_regular_smul_eq`). This gives
the cross identity with `p`.

## One fraction for both round trips

`exists_roundTrip_fraction`: let `p₁`, `p₂` be full-domain continuations of
the integrals from `P(ψ)` to `P(ψ')` and back. Assume both round trips
`p₂ ∘ p₁` and `p₁ ∘ p₂` equal the same scalar on a nonempty open set `E` of
common regular parameters. Let `a / b` be the fraction of the coefficient of
`p₂ ∘ p₁` extracted by a vector `v` and a functional `ℓ` with `ℓ v = 1`
(`continuedCompositeRationalScalar_spec`). Then at every common regular
parameter `b ≠ 0`, and both round trips equal `a / b`.

`rationalUnramifiedScalarContinuation` extends scalarity from `E` to all common
regular parameters, for each order separately. The two extracted fractions
agree on `E`, hence everywhere (`rationalUnramifiedRegular_eq_zero_of_isOpen`).

`continuedCompositeRationalScalar_swap`: under the same hypotheses, the fraction
extracted from `p₁ ∘ p₂` on the compact picture of `P(ψ')` by a normalized
pair `(v', ℓ')` is the same element of the function field as the fraction
extracted from `p₂ ∘ p₁`. Both regular presentations take the common value on
`E`, so their cross difference vanishes on `E` and therefore everywhere.

## The pole data

`exists_pairPoleData`: assume `U(ψ) ∩ U(ψ') = 1`, inverse modular characters
on `M(F)`, and `K` stable under both Levi projections. Let `Y` be irreducible
and admissible with an invariant positive definite form, and let `p₁`, `p₂`
be full-domain continuations as above, with nonempty open subsets `D₁`, `D₂`
of their domains. Assume both round trips are the same scalar on a nonempty
open set `E` of common regular parameters. Let `S` be the fraction extracted
from `p₂ ∘ p₁` by `(v, ℓ)` with `ℓ v = 1`, and assume `S ≠ 0` and `S⁻¹` regular
at every unitary parameter. Then there are:

- pole presentations `pres₁`, `pres₂` of `p₁`, `p₂`;
- a list of unitary basis-coordinate poles with product `Q`;
- polynomial operators `N₁`, `N₂` with `Uᵢ · Q · numᵢ = denᵢ · Nᵢ`, where `Uᵢ`
  are the remainders of the two factorizations;
- regular functions `n`, `d` with `n / d = S⁻¹`, `d` nonzero at every unitary
  parameter, and `Q² ∣ n`;
- a constant `C ≥ 0` with `|Q|² |d| ≤ C |n|` at every unitary parameter.

The proof writes `S = a / b` by `exists_roundTrip_fraction`. Since `S ≠ 0`,
`a ≠ 0` and `S⁻¹ = b / a`. `UnitaryRegularScalarPresentation.ofUnitaryRegular`
gives `n / d` with `n a = d b` and `d` free of unitary zeros. The vector `v`
is nonzero because `ℓ v = 1`. `DynamicCommonLeviPairPoleClearing.exists_pairPoleClearing`
then gives `Q`, `N₁`, `N₂` and `Q² ∣ n`.

## A given product

`exists_pairPoleData_of_sqBound`: under the same hypotheses, let `Q` be a
regular function with `|Q(y)|² ≤ C |S⁻¹(y)|` at every unitary parameter `y`,
where `S⁻¹(y)` is the value `rationalUnitaryValue` of the unitary regular
function `S⁻¹`. Then there are unitary pole presentations `pres₁`, `pres₂` and
polynomial operators `N₁`, `N₂` with `Uᵢ · Q · numᵢ = denᵢ · Nᵢ`. The proof
builds `n / d = S⁻¹` as above. The value of `S⁻¹` at a unitary `y` is
`n(y) / d(y)` (`rationalUnitaryValue_eq`). So the hypothesis becomes
`|Q|² |d| ≤ C |n|`, and `DynamicCommonLeviPairPoleClearing.exists_pairPoleClearing_of_sqBound`
gives the operators.
