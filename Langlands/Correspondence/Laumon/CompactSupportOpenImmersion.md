# Compactly supported cohomology of a compactly supported direct image

The module `Langlands.Correspondence.Laumon.CompactSupportOpenImmersion`, namespace
`Langlands.Henniart.Laumon`, proves `H^r_c(X_k̄, Rf_!K) ≅ H^r_c(Y_k̄, K)` with Frobenius, for a
separated quasi-compact morphism `f : Y → X` locally of finite type of separated schemes of
finite type over a finite field and a Weil complex `K` on `Y`. For an extension by zero along a
quasi-compact open immersion it deduces the equality of the dimensions of compactly supported
cohomology (`compactCohomologyDimension`) and of the compact-support Euler characteristics
`χ_c(X_k̄, j_!K) = χ_c(Y_k̄, K)` (`compactEulerCharacteristic`), both of
`Langlands.Correspondence.Laumon.EulerPoincare`.

It imports `Langlands.MathlibBase`, `Langlands.Correspondence.Laumon.EulerPoincare`,
`Langlands.Correspondence.Laumon.WeilRealizationOperations` and, from weil-conjectures,
`WeilConjectures.WeilSheaf.LowerShriekOperations` (`WeilComplex.nonempty_iso_derivedLowerShriek_comp`),
`WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteStalk` (`WeilComplex.derivedLowerShriekCongr`)
and `WeilConjectures.WeilSheaf.FourierTraceAux`
(`AlgebraicGeometry.WeilComplex.cohomologyFrobeniusModuleEquivOfIso`: isomorphic Weil complexes
on `Spec k₀` have equivalent cohomology Frobenius modules `WeilComplex.cohomologyFrobeniusModule`
in every degree).

## Contents

**Weil complexes.** Let `k₀` be a finite field and `l ≠ char k₀` a prime.

- `compactlySupportedCohomologyDerivedLowerShriekEquiv`: for `f : Y → X` as above and a Weil
  complex `K` on `Y`, an equivalence of Frobenius modules
  `H^r_c(X ⊗ k̄, Rf₀!K) ≅ H^r_c(Y ⊗ k̄, K)` (`WeilComplex.compactlySupportedCohomology`, the
  cohomology of `R(a_X)₀!` for the structure morphism `a_X`).

**Bounded constructible complexes.** Let `k` be a finite field with `char k ≠ ℓ`, `X` and `Y`
separated, quasi-compact and locally of finite type over `k`, `j : Y → X` a morphism over `k`
whose underlying morphism is a quasi-compact open immersion, and `K` a bounded constructible
complex on `Y`; `j_!` is `boundedConstructibleOpenImmersionLowerShriek`.

- `compactCohomologyDimension_openImmersionLowerShriek`:
  `dim H^n_c(X_k̄, j_!K) = dim H^n_c(Y_k̄, K)` for every `n`.
- `compactEulerCharacteristic_openImmersionLowerShriek`: `χ_c(X_k̄, j_!K) = χ_c(Y_k̄, K)`.

## Proofs

An isomorphism of Weil complexes on `Spec k₀` gives an equivalence of their cohomology
Frobenius modules (weil-conjectures' `WeilComplex.cohomologyFrobeniusModuleEquivOfIso`). For
`f : Y → X`, weil-conjectures' composition isomorphism
`R(a_X ∘ f)₀! ≅ R(a_X)₀! ∘ Rf₀!` (`WeilComplex.nonempty_iso_derivedLowerShriek_comp`) and the
identification of `R(a_X ∘ f)₀!` with `R(a_Y)₀!`, since `a_X ∘ f = a_Y` for `f` over `k₀`
(`WeilComplex.derivedLowerShriekCongr` with `CategoryTheory.comp_over`), give
`R(a_X)₀!(Rf₀!K) ≅ R(a_Y)₀!K`, hence the equivalence of compactly supported cohomology.

For a bounded constructible complex, the Weil realization of `j_!K` is `Rj₀!` of the Weil
realization of `K` (`weilRealizationOpenImmersionIso` of
`Langlands.Correspondence.Laumon.WeilRealizationOperations`). Composing the equivalence it
induces on `H^n_c(X ⊗ k̄, −)` with the previous one gives a linear equivalence
`H^n_c(X_k̄, j_!K) ≅ H^n_c(Y_k̄, K)`, so the dimensions agree; the Euler characteristics are the
signed sums of these dimensions.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210, literature id `laumon-1987-fourier-weil`: the
compactly supported cohomology `H^n_c(X ⊗ k̄, K)` and the Euler characteristic of Théorème
(2.2.1.2), p. 156. The isomorphism `H^n_c(X ⊗ k̄, j_!K) ≅ H^n_c(U ⊗ k̄, K)` for an open
immersion `j : U → X` is the definition of compactly supported cohomology together with
the composition `R(a_X)_! ∘ j_! ≅ R(a_U)_!` of compactly supported direct images; Laumon uses it
without comment.
