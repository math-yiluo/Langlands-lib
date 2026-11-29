# The Riemann–Hurwitz formula from the comparison of canonical modules

Module `Langlands.Correspondence.Laumon.CurveRiemannHurwitzOfDifferentials`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.MathlibBase`, the statement module
[`Langlands.Correspondence.Laumon.CurveRiemannHurwitz`](CurveRiemannHurwitz.md) and
[`Langlands.AlgebraicGeometry.CurveFinitePullbackDegree`](../../AlgebraicGeometry/CurveFinitePullbackDegree.md).

## `two_mul_genus_sub_two_eq_of_relativeDifferentials_iso`

Here `κ : Type u` is an arbitrary field.

- The schemes `X Y : Scheme.{u}` over `Spec κ` each have `[SmoothOfRelativeDimension 1 (_ ↘ Spec (.of κ))]`,
  `[IsProper (_ ↘ Spec (.of κ))]`, `[GeometricallyConnected (_ ↘ Spec (.of κ))]` and
  `[IsIntegral _]`.
- The morphism `f : Y ⟶ X` has `[f.IsOver (Spec (.of κ))]`, `[IsFinite f]` and
  `hgen : f (genericPoint Y) = genericPoint X`.
- The effective divisor `D : closedPoints Y →₀ ℕ` comes with an isomorphism of `𝒪_Y`-modules
  `e : Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`, with `𝒪_Y(D)` given by
  `(Scheme.Divisor.idealSheaf D).toModulesᵛ`.

With the algebra structure `(f.functionFieldMap hgen).hom.toAlgebra`, the theorem gives the equation

```text
2 * g(Y) - 2 = [κ(Y) : κ(X)] * (2 * g(X) - 2) + D.sum fun y d ↦ d * [κ(y) : κ]
```

in `ℤ`, where `g(_)` is `(_ ↘ Spec (.of κ)).genus` (`AlgebraicGeometry.Scheme.Hom.genus`,
`dim_κ H⁰(Ω¹)`), `[κ(Y) : κ(X)]` is `Module.finrank X.functionField Y.functionField` and
`[κ(y) : κ]` is `(Y ↘ Spec (.of κ)).degreeOver y.1`.

The proof takes degrees `deg = χ(·) - χ(𝒪)` (`AlgebraicGeometry.Scheme.Modules.degree`) on both
sides of `e` (`degree_congr`).

1. `deg Ω¹_{Y/κ} = 2 p_a(Y) - 2` and `deg Ω¹_{X/κ} = 2 p_a(X) - 2` with the arithmetic genus
   `p_a = dim_κ H¹(𝒪)` (`AlgebraicGeometry.Scheme.degree_relativeDifferentials`; its hypothesis
   `H⁰(𝒪) = κ` is the instance `GlobalSectionsBijective.of_geometricallyConnected`, available as
   smooth morphisms are geometrically reduced), and `g = p_a`
   (`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`).
2. `Ω¹` of a smooth curve is invertible (`Scheme.Hom.isInvertible_relativeDifferentials`), as is
   its pullback. The module `𝒪_Y(D)` is invertible by `Scheme.Divisor.isInvertible_idealSheaf` and
   `IsInvertible.isInvertible_dual_toModules`. The degree of the tensor product is the sum of the
   degrees (`AlgebraicGeometry.Scheme.Modules.degree_tensorObj`).
3. `deg f^*Ω¹_{X/κ} = [κ(Y) : κ(X)] deg Ω¹_{X/κ}`
   (`Langlands.AlgebraicGeometry.Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree`).
4. `deg 𝒪_Y(D) = Σ_y d_y [κ(y) : κ]`
   (`AlgebraicGeometry.Scheme.Divisor.degree_dual_toModules_idealSheaf`).

## `curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement`

`(hdiff : CurveDifferentialsDifferentStatement.{u}) (htame : TameCurveDifferentStatement.{u}) :
CurveRiemannHurwitzDifferentStatement.{u}`, in the universe `u` of the statements.

Given the data of the statement, `hdiff` provides conjunct 4,
`curveDifferent f y = curveDifferentExponent f y` for every closed point `y`, and conjunct 5, an
isomorphism `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D_f)` with `D_f = curveDifferent f`.

1. Item 1 is `two_mul_genus_sub_two_eq_of_relativeDifferentials_iso` for `D = D_f`.
2. For item 2, by `Scheme.Divisor.degree_dual_toModules_idealSheaf` and
   `Scheme.Divisor.degree_dual_toModules_idealSheaf_eq_degree` (residue degrees are one over an
   algebraically closed field), the sum of item 1 equals
   `Scheme.Divisor.degree Y ((curveDifferent f).mapRange Nat.cast Nat.cast_zero)`.
3. For item 3, if `e_y` is invertible in `κ` at every closed point `y`, then `htame` gives
   `curveDifferentExponent f y = e_y - 1`, so by conjunct 4 each summand
   `(e_y - 1) [κ(y) : κ]` of the `finsum` of item 3 equals `(curveDifferent f y) [κ(y) : κ]`. That
   function is supported in the finite support of `curveDifferent f`
   (`finsum_eq_sum_of_support_subset`), on which its sum is the `Finsupp.sum` of item 1.

The separability hypothesis of the target is passed on to `hdiff` and `htame`.

## Sources

- Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286 (1965), §4, proof of Lemme 1, pp. 133–134
  (literature ID `raynaud-1965-bourbaki-286-euler-poincare`, SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`). Raynaud quotes the Hurwitz formula
  `χ(C') = [K' : K] χ(C) + d(K' : K)` with `χ = 2 - 2g`, whose different term needs a minus
  sign, as explained in the Markdown of the statement module. The proof here obtains the
  corrected formula by taking degrees in `Ω¹_{Y} ≅ f^*Ω¹_{X} ⊗ 𝒪_Y(D_f)`.
- Serre, *Local Fields*, III §6, Prop. 13, p. 58 (literature ID `serre-1979-local-fields`), for
  the tame different `δ_y = e_y - 1` that item 3 uses through `TameCurveDifferentStatement`.
  The retained PDF has SHA-256 `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.

## Axioms

`#print axioms curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement`
reports only `propext`, `Classical.choice` and `Quot.sound`.
