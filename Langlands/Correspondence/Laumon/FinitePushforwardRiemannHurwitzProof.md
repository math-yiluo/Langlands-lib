# The Riemann–Hurwitz clause of the finite-pushforward conductor formulas

`Langlands.Henniart.Laumon.finitePushforwardRiemannHurwitz` has type
`FinitePushforwardRiemannHurwitzStatement.{u}`.
[Statement](FinitePushforwardConductorReduction.md)

## Statement

Let `k : Type u` be a finite field, `ℓ` a prime with `ringChar k ≠ ℓ`, and `X Y : Over (Spec k)`
integral curves, smooth of relative dimension `1`, separated and of finite type over `k`. Let
`f : Y ⟶ X` be a morphism over `k` with `f.left` finite, mapping the generic point to the generic
point, with `κ(Y)/κ(X)` separable of degree `n`. If `X` is proper over `k`, then:

1. the different exponent `δ_y = curveDifferentExponent f.left y` is nonzero for only finitely
   many points `y` of `Y` with finite residue field;
2. `χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg y · δ_y`, where `χ_c` is
   `compactEulerCharacteristic` of the monoidal unit, `deg y = [κ(y) : k]` is
   `Y.hom.degreeOver y`, and the `finsum` runs over `Y.left.finitePoints`.

Neither curve is assumed geometrically connected over `k`.

## Proof

The module imports
[`Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`](FinitePushforwardConductorReduction.md)
for the statement, and
[`CompactEulerCharacteristicConstantField`](CompactEulerCharacteristicConstantField.md) and
[`CurveRiemannHurwitzEulerCharacteristic`](CurveRiemannHurwitzEulerCharacteristic.md) for the
two ingredients. Through them it uses
[`Langlands.AlgebraicGeometry.CurveConstantField`](../../AlgebraicGeometry/CurveConstantField.md).

1. *`Y` is proper.* `Y.hom = f.left ≫ X.hom` (`Over.w f`), and a finite morphism is proper.
2. *Constant field of `X`.* `Langlands.AlgebraicGeometry.exists_constantField` gives
   `κ = Γ(X, 𝒪_X)`, finite and separable over `k`, with `q : X.left ⟶ Spec κ` proper, smooth of
   relative dimension `1` and geometrically connected, with `q ≫ Spec.map (k → κ) = X.hom` and
   `κ → Γ(X, 𝒪_X)` bijective. The field `κ` is finite, hence perfect.
3. *`Y` over `κ`.* Make `X.left` a `κ`-scheme through `q` and `Y.left` one through `f.left ≫ q`,
   so that `f.left` is a morphism over `κ`. Since `(f.left ≫ q) ≫ Spec.map (k → κ) = Y.hom` is
   smooth of relative dimension `1` and `κ/k` is finite separable, `f.left ≫ q` is smooth of
   relative dimension `1` (`Langlands.AlgebraicGeometry.smoothOfRelativeDimension_of_comp_specMap`).
   It is proper as a composite of proper morphisms. `Y` need not be geometrically connected over
   `κ`.
4. *Riemann–Hurwitz over `κ`.* `exists_relativeDifferentials_iso_different` gives an effective
   divisor `D` on `Y` with `D y = δ_y` at every closed point and
   `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`. Then `neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso`
   gives `-2 χ_κ(𝒪_Y) = n (-2 χ_κ(𝒪_X)) + Σ_y D(y) [κ(y) : κ]`.
5. *From `κ` to `k`.* With `d = [κ : k]`, `χ_k(𝒪_Z) = d χ_κ(𝒪_Z)` for `Z = X, Y`
   (`Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul`), and `deg y = d [κ(y) : κ]`
   (`Langlands.AlgebraicGeometry.degreeOver_comp_specMap`).
6. *Étale Euler characteristics.* `χ_c(Z_k̄, ℚ̄_ℓ) = 2 χ_k(𝒪_Z)` for `Z = X, Y`
   (`compactEulerCharacteristic_unit_eq_two_mul_eulerChar`).
7. *Points.* On a scheme locally of finite type over a finite field the points with finite
   residue field are the closed points (`AlgebraicGeometry.Scheme.Hom.finitePoints_eq_closedPoints`).
   Transporting along the equivalence `Set.equivOfEq` of the two index types, `δ` corresponds to
   `D`. The support of `δ` is the preimage of the finite set `D.support`, which proves the first
   clause. The `finsum` of `deg y · δ_y` is the finite sum over `D.support`
   (`finsum_eq_sum_of_support_subset`), which is `d · Σ_y D(y) [κ(y) : κ]` by step 5.

Multiplying the identity of step 4 by `-d` and substituting steps 5–7 gives
`2 χ_k(𝒪_Y) = n · 2 χ_k(𝒪_X) - d Σ_y D(y) [κ(y) : κ]`, which is the second clause
(`linear_combination`).

## Source

Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, §4, proof of Lemme 1 (printed p. 134), uses the formula of Hurwitz for a finite
separable morphism of curves and prints it as `χ(C') = [K' : K] χ(C) + d(K' : K)`. The plus sign
is an error under Raynaud's own conventions: `χ(C) = 2 - 2g` (printed p. 129) and `d(K' : K)` is
the degree of the discriminant (printed p. 131), so the Hurwitz formula reads
`χ(C') = [K' : K] χ(C) - d(K' : K)`. The statement and the Lean theorem use this corrected
sign: the different term is subtracted. The proof here derives the
formula without assuming geometric connectedness. It uses the constant field of `X` and the
coherent form of the Riemann–Hurwitz formula, whose different term comes from Serre, *Local
Fields*, III §7, Prop. 14.

## Sources

- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes (d'après Ogg–Šafarevič et Grothendieck)*, Séminaire Bourbaki 286 (1964/65),
  Séminaire Bourbaki 9 (1966), 129–147, `raynaud-1965-bourbaki-286-euler-poincare`, §4, proof of
  Lemme 1, printed p. 134; conventions on printed pp. 129 and 131. SHA-256
  `fd0cf10b653f40e43f2ef7211fed427b7c5c80022c42bedecbf1544b050baa40`.
- Jean-Pierre Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979,
  `serre-1979-local-fields`, Chapter III, §7, Proposition 14, printed pp. 59–60. SHA-256
  `109b461d42915da70771c70c4b551a363fc1f33412331ae2671c5c85be433112`.

## Axioms

`#print axioms Langlands.Henniart.Laumon.finitePushforwardRiemannHurwitz`, checked in the pinned
environment, lists only `propext`, `Classical.choice` and `Quot.sound`. The theorem has the single
universe parameter `u`.
