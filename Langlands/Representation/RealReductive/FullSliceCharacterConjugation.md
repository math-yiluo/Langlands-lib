# Conjugation invariance of regular characters on a full slice

This module proves two conjugation invariance results for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`.

## The Weyl discriminant

`RealReductiveGroup.weylDiscriminant_mul_mul_inv` states `R.weylDiscriminant (g * x * g⁻¹) =
R.weylDiscriminant x` for all `g, x ∈ G`. `weylDiscriminantCoefficients_mul_mul_inv` proves the
same for each coefficient of `det((T + 1) I - Ad x)` on the Lie algebra, and
`isRegular_mul_mul_inv_iff` deduces that `g x g⁻¹` is regular exactly when `x` is.

The proof uses only `Ad(g x g⁻¹) = Ad g ∘ Ad x ∘ (Ad g)⁻¹`: the two endomorphisms are conjugate,
so they have the same characteristic polynomial (`LinearEquiv.charpoly_conj`), and the Weyl
discriminant is read off the coefficients of that polynomial. Unlike
`RealReductiveGroup.weylDiscriminant_conj`, this needs no connectedness hypothesis on `R`.

## Regular characters

`RealReductiveGroup.fullSliceCharacter_mul_mul_inv` assumes that the zero group of `R` is all of
`G` (`h₀ : R.zeroGroup = ⊤`) and that the split Lie component is `0`
(`hs : R.lieSplitComponent = ⊥`). Let `Θ` be a regular character function of a Hilbert
representation `π` (`IsRegularCharacterFunction π χ μ Θ`) for a Haar measure `μ` of `⁰G`. Then
`Θ(y g y⁻¹) = Θ(g)` for every `y ∈ G` and every regular `g ∈ G`; both sides are read through the
identification `R.fullSliceEquiv h₀` of `⁰G` with `G`.

The proof follows `fullSliceCharacter_mul` in `FullSliceRegularCharacter`, with conjugation in
place of left translation.

1. Transport `μ` to a Haar measure `m` on `G` and write `D = Θ ∘ (R.fullSliceEquiv h₀).symm`.
   By `locallyIntegrable_fullSliceCharacter`, `D` is locally integrable. By
   `mem_testFunction_of_fullSlice`, every smooth compactly supported `f` on `G` is a test
   function, so `π(f) = ∫ f(x) π(x) dm(x)` is trace class with trace `∫ f D dm`.
2. Conjugation `φ(x) = y x y⁻¹` is a topological group automorphism, so `φ_* m` is again a Haar
   measure and equals `κ m` for some `κ ≥ 0` (`Measure.isMulLeftInvariant_eq_smul`).
3. Let `f` be a test function and `f'(x) = f(y⁻¹ x y)`. Changing variables gives
   `κ π(f') = π(y) π(f) π(y⁻¹)`. Then `operatorTraceCyclicity` and `π(y⁻¹) π(y) = 1` give
   `tr(κ π(f')) = tr π(f)`. Changing variables in the trace formula again gives
   `∫ f(x) D(y x y⁻¹) dm = ∫ f D dm`.
4. `x ↦ D(y x y⁻¹)` is locally integrable, because `φ_* m = κ m`. So the two functions agree
   almost everywhere (`ae_eq_of_integral_contMDiff_smul_eq`). Both are continuous on the open
   regular set, which is stable under conjugation, so they agree at every regular point
   (`Measure.eqOn_open_of_ae_eq`).

The trace character follows the convention of Knapp (1986), §X.1, printed pp. 333–334. That the
character is a class function is the classical consequence of the trace formula
`tr π(f) = ∫ f Θ`.
