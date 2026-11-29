# The Riemann–Hurwitz formula with the different

`Langlands.Henniart.Laumon.curveRiemannHurwitzDifferent` has type
`CurveRiemannHurwitzDifferentStatement.{u}`. The field `κ : Type u` is perfect, and
`X Y : Scheme.{u}` are smooth proper geometrically connected integral curves over `κ`. The
finite `κ`-morphism `f : Y ⟶ X` sends the generic point to the generic point and induces a
separable extension of function fields of degree `n = [κ(Y) : κ(X)]`. Write
`g(Z) = dim_κ H⁰(Z, Ω¹_{Z/κ})` and `D_f = ∑_y δ_y [y]` for the different divisor.
[Statement and conventions](CurveRiemannHurwitz.md)

The theorem proves the three equalities in `ℤ`.

1. `2g(Y) − 2 = n (2g(X) − 2) + ∑_y [κ(y) : κ] δ_y`, with the sum over the support of `D_f`.
2. If `κ` is algebraically closed, `2g(Y) − 2 = n (2g(X) − 2) + deg D_f`.
3. If every closed point has ramification index `e_y` invertible in `κ`, then
   `2g(Y) − 2 = n (2g(X) − 2) + ∑ᶠ_y [κ(y) : κ] (e_y − 1)`, with the finite-support sum over
   the closed points of `Y`.

The proof applies `curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement`
to `curveDifferentialsDifferentStatement.{u}` and `tameCurveDifferentStatement.{u}`. The
differentials theorem supplies `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D_f)` and identifies each coefficient
`δ_y` with `curveDifferentExponent f y`. The degree computation gives the first formula. It
uses residue degree one for the second and replaces each `δ_y` by `e_y − 1` using the tame
different theorem for the third.
[Differentials and the different](CurveDifferentialsDifferent.md)
[Degree computation](CurveRiemannHurwitzOfDifferentials.md)
[Tame different](TameCurveDifferent.md)

## Sources

- Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), §4, proof of Lemme 1, pp. 133–134
  (`raynaud-1965-bourbaki-286-euler-poincare`, SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`). In Raynaud's convention
  `χ = 2 − 2g`, the different term on p. 134 has a minus sign after correcting the printed
  formula. [Sign calculation](CurveRiemannHurwitz.md)
- Serre, *Local Fields*, III §6, Prop. 13, p. 58, for the tame different
  (`serre-1979-local-fields`, SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`).

## Axioms

`#print axioms Langlands.Henniart.Laumon.curveRiemannHurwitzDifferent` reports
`propext`, `Classical.choice` and `Quot.sound`.
