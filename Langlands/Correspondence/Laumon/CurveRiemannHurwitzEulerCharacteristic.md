# The Riemann–Hurwitz formula in terms of `χ(𝒪)`

Module `Langlands.Correspondence.Laumon.CurveRiemannHurwitzEulerCharacteristic`, namespace
`Langlands.Henniart.Laumon`.

Let `κ` be a perfect field, `X` and `Y` smooth proper integral curves over `κ` with
`H⁰(X, 𝒪_X) = κ`, and `f : Y ⟶ X` a finite morphism over `κ` mapping the generic point to the
generic point, with `κ(Y)/κ(X)` separable of degree `n`. The module proves
`-2 χ(Y, 𝒪_Y) = n · (-2 χ(X, 𝒪_X)) + Σ_y δ_y [κ(y) : κ]`. Here `χ(Z, 𝒪_Z) = h⁰(𝒪_Z) - h¹(𝒪_Z)`
over `κ`, `δ_y` is the different exponent `curveDifferentExponent f y`, and `y` runs over the
closed points of `Y`. The curve `Y` need not be geometrically connected over `κ`, and
`H⁰(Y, 𝒪_Y)` may be a proper extension of `κ`. When both curves are geometrically connected over
`κ`, `-2 χ(𝒪) = 2g - 2` and the formula is `2g(Y) - 2 = n (2g(X) - 2) + Σ_y [κ(y) : κ] δ_y`,
the first clause of `CurveRiemannHurwitzDifferentStatement` (module
`Langlands.Correspondence.Laumon.CurveRiemannHurwitz`). That statement assumes both curves
geometrically connected; the form with `-2 χ(𝒪)` holds without this assumption.

The formula is the combination of the last two results below. The module states it in two steps
because the second step does not use that `κ` is perfect.

## Main results

* `degree_relativeDifferentials_eq_neg_two_mul_eulerChar`: for a smooth proper curve `X` over a
  field `k`, `deg Ω¹_{X/k} = -2 χ(X, 𝒪_X)`, where `deg ℒ = χ(ℒ) - χ(𝒪_X)`
  (`Scheme.Modules.degree`). No hypothesis `H⁰(X, 𝒪_X) = k` is needed.
* `exists_relativeDifferentials_iso_different κ f hgen hsep`: let `κ` be perfect, `X` and `Y`
  integral and smooth of relative dimension `1` over `κ` with `Y` quasi-compact, and `f` finite
  over `κ` with `f η_Y = η_X` and `κ(Y)/κ(X)` separable. There is a finitely supported
  `D : closedPoints Y →₀ ℕ` with `D y = δ_y` for every closed point `y` and
  `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`, where `𝒪_Y(D)` is the dual of the ideal sheaf of `D`
  (`(Scheme.Divisor.idealSheaf D).toModulesᵛ`). Neither properness nor geometric connectedness
  is assumed.
* `neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso κ X Y f hgen D e`: let `X` and `Y` be
  smooth proper integral curves over a field `κ` with `κ → Γ(X, 𝒪_X)` bijective
  (`Scheme.GlobalSectionsBijective κ X`), and let `f` be finite over `κ` with `f η_Y = η_X`.
  Let `D` be an effective divisor on `Y` and `e : Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`. Then
  `-2 χ(Y, 𝒪_Y) = [κ(Y) : κ(X)] · (-2 χ(X, 𝒪_X)) + Σ_y D(y) [κ(y) : κ]`, the sum being
  `Finsupp.sum D` with `[κ(y) : κ] = (Y ↘ Spec κ).degreeOver y`.

## Proofs

*Degree of `Ω¹`.* Serre duality (`Scheme.serreDuality`) for `ℱ = 𝒪_X` in degree `0` and
`𝒪_Xᵛ ⊗ Ω¹ ≅ Ω¹` (`Scheme.Modules.nonempty_dual_unit_iso`) give
`h¹(Ω¹) = dim (H⁰(𝒪_X))^∨ = h⁰(𝒪_X)`. By `Scheme.finrankH_relativeDifferentials_zero_eq_arithmeticGenus`,
`h⁰(Ω¹) = p_a = h¹(𝒪_X)`. Writing `χ = h⁰ - h¹` for both
(`Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one`) gives
`deg Ω¹ = (h¹(𝒪) - h⁰(𝒪)) - (h⁰(𝒪) - h¹(𝒪)) = -2 χ(𝒪_X)`.

*The isomorphism with the different.* The proof is the last part of the proof of
`curveDifferentialsDifferentStatement` (module
`Langlands.Correspondence.Laumon.CurveDifferentialsDifferent`), whose ingredients do not use
properness or geometric connectedness. The scheme `Y` is Noetherian. The sheaves
`Ω¹_{X/κ}`, `Ω¹_{Y/κ}` and `f^*Ω¹_{X/κ}` are invertible. At a closed point `y`, the zero scheme
of `φ : f^*Ω¹_{X/κ} ⟶ Ω¹_{Y/κ}` (`differentialsPullbackHom`) has order `δ_y`
(`ordAt_zeroLocus_differentialsPullbackHom`). This is the curve case of Serre, *Local Fields*,
III §7, Prop. 14. Applying the lemma at one closed point shows that `φ` is a nonzero morphism of
sheaves (its fibre at a ramified point may vanish), so its zero scheme is an invertible ideal
sheaf (`Scheme.Modules.Hom.isInvertible_zeroLocus`). It is therefore
the ideal sheaf of an effective divisor `D` (`exists_eq_idealSheaf`), and
`Scheme.Divisor.ordAt_idealSheaf` gives `D y = δ_y`. Finally
`Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj` turns `φ` into
`Ω¹_{Y/κ} ≅ 𝒪_Y(D) ⊗ f^*Ω¹_{X/κ}`, and the braiding swaps the factors.

*Taking degrees.* All sheaves in `e` are invertible. By `Scheme.Modules.degree_congr` and
`Scheme.Modules.degree_tensorObj`, `deg Ω¹_Y = deg f^*Ω¹_X + deg 𝒪_Y(D)`. Next,
`deg f^*Ω¹_X = [κ(Y) : κ(X)] · deg Ω¹_X`
(`Langlands.AlgebraicGeometry.Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree`,
which uses the bijectivity hypothesis on `X`). Also `deg 𝒪_Y(D) = Σ_y D(y) [κ(y) : κ]`
(`Scheme.Divisor.degree_dual_toModules_idealSheaf`). Substituting
`deg Ω¹ = -2 χ(𝒪)` on `X` and on `Y` gives the formula.

## Sources and provenance

- Jean-Pierre Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979,
  `serre-1979-local-fields`, Chapter III, §7, Proposition 14, printed pp. 59–60 (the annihilator
  of the module of differentials is the different). SHA-256 `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.
  It enters through `ordAt_zeroLocus_differentialsPullbackHom`.

The proof of `degree_relativeDifferentials_eq_neg_two_mul_eulerChar` is adapted from the proof of
`AlgebraicGeometry.Scheme.degree_relativeDifferentials` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), file
`WeilConjectures/AlgebraicGeometry/Curve/RiemannRoch.lean`, SHA-256
`f514659ac2ef041af91d7d6d39f80630679fad488b7ccb9f65dac2c2bf4e849d`, Copyright (c) 2026 Claude,
Apache License 2.0 (`licenses/WeilConjectures/LICENSE`). That theorem proves
`deg Ω¹ = 2 p_a - 2` under the hypothesis that `k → Γ(X, 𝒪_X)` is bijective. The adaptation drops
that hypothesis and keeps `h⁰(𝒪_X)` in the result. The modification notice is in the header of
the Lean file.

## Axioms

Every theorem of this module is used in the proof of
`Langlands.Henniart.Laumon.finitePushforwardRiemannHurwitz` (module
`Langlands.Correspondence.Laumon.FinitePushforwardRiemannHurwitzProof`), and `#print axioms` for
that theorem, checked in the pinned environment, lists only `propext`, `Classical.choice` and
`Quot.sound`.
