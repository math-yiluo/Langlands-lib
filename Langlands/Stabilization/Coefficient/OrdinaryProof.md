# Proof of the ordinary coefficient comparison

In `Langlands.Stabilization.Coefficient.OrdinaryProof`, the theorem
`arthurKottwitzCoefficient` proves `ArthurKottwitzCoefficientStatement` from
[`Ordinary`](Ordinary.md). It identifies all four rational coefficients with
`τ₁(G) τ₁(H)⁻¹ |Out(G')|⁻¹`. The separate theorem `kottwitzLambda` gives the dual
interpretation of the outer automorphism order when the action of `W` on `Ĝ` factors
through a finite quotient.

## Statement

Let `L` be a matrix L-group with reductive dual group (`MatrixLGroup.IsReductiveModel`), `D` a
standard endoscopic datum for `L` whose dual group `Ĝ' = D.dual` satisfies
`HasDiagonalCartan`, and `A : GlobalData F D` global elliptic data over a number field `F`. Write
`U = fixedG L.untwisted` for the fixed ambient centre, `V = fixedH D` for the fixed endoscopic
centre and `O = D.Out`. The main theorem gives the following conclusions.

* The induced lattice twist `A.θ` is the identity, `j A = 1` and the component order of
  `κ_G = kappaG L.untwisted` is `1`.
* The central lifting index `centralDefect D` is `1`, and `barredAutOrder D = |O|`.
* The ambient factor `ksAmbient A` of Kottwitz–Shelstad, Lemma 6.4.B, is `τ₁(G) = A.G.tau`.
* `mwCoefficient A = arthurCoefficient A = kottwitzCoefficient A = ksCoefficient A`, where
  `kottwitzCoefficient A = τ₁(G) τ₁(H)⁻¹ |O|⁻¹`, and this number is positive.

## Inputs

The proof specializes the general coefficient formulas to `L.untwisted` and the trivial
cocycle.

* `mwArthurCoefficient` in [`ComparisonProof`](ComparisonProof.md) proves
  `MWArthurCoefficientStatement` ([`Comparison`](Comparison.md)). It compares the coefficients
  of Mœglin–Waldspurger, Arthur and Kottwitz–Shelstad. It gives the criterion
  `mwCoefficient A = arthurCoefficient A ↔ (kappaRestriction A.θ surjective ∧ centralDefect D = 1)`.
* `deltaFacts` in [`DeltaProof`](DeltaProof.md) proves `DeltaStatement`
  ([`Delta`](Delta.md)), including `overlap D = neutral U ⊓ V` and `U ≤ D.outKernel`.
* `automorphismIndices` in [`AutomorphismsProof`](AutomorphismsProof.md) proves
  `AutomorphismIndicesStatement` ([`Automorphisms`](Automorphisms.md)). It gives the component
  order of `centralQuotient D` as `[D.outKernel : D.outKernel ∩ (Ĝ' ⊔ U⁰)]`, where
  `U⁰ = neutral U`. It also gives `barredAutOrder D = centralDefect D · |O|`.
* `arthurDeterminant` in [`ArthurDeterminantProof`](ArthurDeterminantProof.md) proves
  `ArthurDeterminantStatement` ([`ArthurDeterminant`](ArthurDeterminant.md)). In particular,
  `j A = |π₀(κ_G)|` if and only if `kappaRestriction A.θ` is surjective. This restriction
  is surjective when `A.θ = 1`.
* For a standard datum in a reductive model, `D.outKernel = Ĝ'`. This is
  `StandardOutKernelStatement` in [`Out`](../../Endoscopy/Data/Out.md), proved by
  `standardOutKernel` in [`StandardOutKernelProof`](../../Endoscopy/Data/StandardOutKernelProof.md).

## Proof

1. **The twist is trivial** (`ordinary_twist`). The matrix twist of `L.untwisted` is `1`, so
   the field `A.twist` gives, for every `z ∈ Z(Ĝ)`, `A.G.eval z (pull m) = A.G.eval z m` for
   all `m`. Since `A.G.eval` is onto the characters of `A.G.M`, every character `f` of the
   split lattice satisfies `f (splitMap (pull m)) = f (splitMap m)`. The split lattice is a
   finitely generated torsion-free `ℤ`-module, hence free. On a free `ℤ`-module, characters with
   values in `ℂˣ` separate points (`separate`). Indeed, evaluating the character
   `x ↦ 2^{xᵢ}` determines the `i`-th coordinate since integer powers of `2` are distinct.
   Hence
   `θ (splitMap m) = splitMap (pull m) = splitMap m`, and `θ = 1` because `splitMap` is onto.
2. **`κ_G` is connected.** `kappaG L.untwisted = neutral U ⊓ Cent({1}) = neutral U`. The group
   `neutral U` is the image of the connected component of `1` in `U`, so it is connected and
   its component order is `1` (`neutral_order`).
3. **`j A = 1`.** By step 1 the determinant statement makes `kappaRestriction A.θ` surjective,
   so `j A = |π₀(κ_G)| = 1`.
4. **The fixed centre lies in the endoscopic dual.** By the delta statement and
   `D.outKernel = Ĝ'`, `U ≤ Ĝ'`. Elements of `U` centralize the L-group and `D.group ≤ L.group`,
   so `U ≤ V`. Hence `overlap D = neutral U ⊓ V = neutral U`.
5. **Central indices.** `centralDefect D = [D.outKernel : D.outKernel ∩ (Ĝ' ⊔ U)] = 1` because
   `D.outKernel = Ĝ'`. Likewise the component order of `centralQuotient D` is `1`, and the
   automorphism statement gives `barredAutOrder D = 1 · |O| = |O|`.
6. **Kottwitz–Shelstad's ambient factor.**
   `ksAmbient A = τ₁(G) · |π₀(centralQuotient D)|⁻¹ · |π₀(overlap D)| = τ₁(G) · 1 · |π₀(neutral U)| = τ₁(G)`
   by steps 2, 4 and 5.
7. **The four coefficients.** Steps 3 and 5 verify the criterion of the comparison statement,
   so `mwCoefficient A = arthurCoefficient A`. The comparison statement also gives
   `ksCoefficient A = j A · mwCoefficient A = mwCoefficient A`. By step 6,
   `ksCoefficient A = ksAmbient A · |O|⁻¹ · τ₁(H)⁻¹ = τ₁(G) τ₁(H)⁻¹ |O|⁻¹ = kottwitzCoefficient A`.
   Positivity follows from `0 < ksCoefficient A` in the comparison statement.

## Kottwitz's λ

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.4, p. 393, writes
`ι(G, H) = τ₁(G) τ₁(H)⁻¹ λ⁻¹`, where `λ` is the order of `Aut(H, s, η)/H_ad(F)`. By Kottwitz,
*Stable trace formula: cuspidal tempered terms* (1984), §8.1 and (7.6.1), this is the order of
`Aut(s, ρ)/Ĥ`, defined by the conditions (7.2.1)–(7.2.3).

`kottwitzLambda` uses `MatrixLGroup.IsReductiveModel` and `MatrixLGroup.HasFiniteAction`
and needs no `HasDiagonalCartan` hypothesis. It proves that Kottwitz's
conditions `D.IsKottwitzAut g` cut out exactly `D.aut`, that `|O| = |D.AutModDual|`, and so
`kottwitzCoefficient A = τ₁(G) τ₁(H)⁻¹ |D.AutModDual|⁻¹`. The first assertion follows by
applying `kottwitzAut` from [`KottwitzAutProof`](../../Endoscopy/Data/KottwitzAutProof.md)
with the ellipticity in `A.elliptic`. The second follows from
`EndoscopicDatum.card_out_eq_of_outKernel_eq` applied to `standardOutKernel L D hL`.
Kottwitz's (7.6.1), the identification of `Aut(H, s, η)/H_ad(F)` with `Aut(s, ρ)/Ĥ`, is not
formalized here.
