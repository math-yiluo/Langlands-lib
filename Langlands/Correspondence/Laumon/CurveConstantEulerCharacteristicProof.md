# The Euler characteristic of a curve with constant coefficients

`Langlands.Henniart.Laumon.curveConstantEulerCharacteristic` has type
`CurveConstantEulerCharacteristicStatement.{u}`.
[Statement and conventions](EulerPoincare.md)

Let `k : Type u` be a finite field and `X : Over (Spec (.of k))` a proper smooth geometrically
connected curve (`[SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
[GeometricallyConnected X.hom]`) of genus `g = X.hom.genus`. The theorem proves both clauses.

1. Let `Λ : Type (u + 1)` be a finite field with `ringChar Λ ≠ ringChar k`. Every
   `H^i(X_k̄, Λ)` (`torsionCompactCohomology Λ X.hom (constantTorsionSheaf Λ X.left) i`) is
   finite-dimensional, only finitely many have nonzero dimension, and
   `torsionCompactEulerCharacteristic = 2 − 2g`.
2. Let `ℓ` be a prime with `ringChar k ≠ ℓ`. Only finitely many
   `compactCohomologyDimension k ℓ X 𝟙_ n` are nonzero, and
   `compactEulerCharacteristic k ℓ X 𝟙_ = 2 − 2g`, for the monoidal unit `𝟙_` of
   `Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧`.

The module imports `Langlands.MathlibBase`, the statement module and
[`Langlands.Correspondence.Laumon.CurveConstantCohomology`](CurveConstantCohomology.md). That
module provides the dimension in each degree, and the proof only assembles them.

- Finite coefficients. Finite-dimensionality in every degree is
  `finiteDimensional_torsionCompactCohomology_constant`. The dimensions are `1`, `2g`, `1` in
  degrees `0, 1, 2` (`finrank_torsionCompactCohomology_constant_zero`, `_one`, `_two`) and `0`
  in all other degrees (`finrank_torsionCompactCohomology_constant_eq_zero`).
- `ℓ`-adic coefficients. The dimensions are `1`, `2g`, `1` in degrees `0, 1, 2`
  (`compactCohomologyDimension_unit_zero`, `_one`, `_two`) and `0` in all other degrees
  (`compactCohomologyDimension_unit_eq_zero`).

In both cases `support_finite_and_alternatingSum_eq_two_sub_two_mul` turns these dimensions into
finiteness of the support and the alternating sum `1 − 2g + 1 = 2 − 2g`. The Euler
characteristics `torsionCompactEulerCharacteristic` and `compactEulerCharacteristic` are by
definition these alternating `finsum`s.

The route differs from Raynaud's in two places. In degree one, the `ℓ`-adic dimension comes from
the degree of the factor `P_1` of the zeta function, not from the Tate module of the Jacobian.
The finite-coefficient dimensions are deduced from the cardinalities of `H^q(X_k̄, ℤ/ℓ)` for
`ℓ = char Λ`, through an `𝔽_ℓ`-basis of `Λ`. See
[`CurveConstantCohomology`](CurveConstantCohomology.md).

## Sources

- Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), p. 129 (`χ(C, ℤ/nℤ) = χ(C) = 2 − 2g`), used in
  the proof of Lemme 1, pp. 133–134; p. 136 for `H⁰ = H² = ℤ_ℓ` and `H¹ = T_ℓ J`
  (`raynaud-1965-bourbaki-286-euler-poincare`, SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`).

## Axioms

`#print axioms Langlands.Henniart.Laumon.curveConstantEulerCharacteristic` reports `propext`,
`Classical.choice` and `Quot.sound`. The theorem has the single universe parameter `u`.
