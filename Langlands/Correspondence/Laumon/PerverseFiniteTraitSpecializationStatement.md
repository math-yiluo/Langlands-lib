# Specialization in degree −1 for a perverse complex at a finite trait

The module `Langlands.Correspondence.Laumon.PerverseFiniteTraitSpecializationStatement` states
two propositions in the namespace `Langlands.Henniart.Laumon`. Together they split
`PerverseFiniteTraitVanishingDegreeStatement` (module
`Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement`) into a formal step and a
geometric step. That statement is the local calculation of Laumon (1987), (2.3.2), printed
pp. 159–160. Both propositions use the same universe `u`.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k`, a finite field `κ` over `k`, an element `a ∈ κ`, and
a bounded constructible `ℚ̄_ℓ`-complex `F` on the affine line `A = fourierLine k`, with
coefficients `Λ[ℓ] = Profinite.padicAlgClRingObj ℓ`. Pull `F` back along the henselian trait
`finiteFourierTargetTrait k κ a` of `A` at the closed point under `a`, and work on the identity
chart `𝟙 (Spec (endRing κ))` with `ι = endStrictRingHom κ`. On that chart,
`nearbySpecialization` is the specialization map `Li^* B ⟶ Ψ(B)` from the restriction of a
complex `B` to the special fibre to its nearby cycles. `finiteFourierTargetPoint κ` is the
geometric special point `s̄`. `pointComplexMap` turns a map of complexes on `s̄` into the
induced map of complexes of `Γ(Λ[ℓ])`-modules of sections. Its cohomology in degree `n` is the
map that the specialization induces from `Hⁿ(F_s̄)` to `Hⁿ(Ψ(F)_s̄)`.

## Statements

- `PerverseFiniteTraitSpecializationInjectiveStatement`: if the Weil realization of `F` is
  perverse (`WeilComplex.IsCurvePerverse`, with `A` viewed over `Spec k`), then specialization
  at `s̄` is injective on cohomology in degree `−1`. The statement takes the stalk at
  `finiteFourierTargetPoint κ` of `nearbySpecialization`, applied to the pullback of `F` along
  `finiteFourierTargetTrait k κ a`. It applies `pointComplexMap` and the homology functor in
  degree `−1`, and asserts that the resulting linear map is injective.

  This is the injectivity in Laumon (2.3.2), printed p. 160: for perverse `K'`, the long exact
  sequence reduces to `0 ⟶ 𝓗⁻¹(K'_s̄) ⟶ F'_η̄ ⟶ R⁻¹Φ(K') ⟶ 𝓗⁰(K'_s̄) ⟶ 0`, the other terms
  being zero. Here `F' = 𝓗⁻¹(K')|_{U'}` is the lisse sheaf of (2.3.1), printed p. 157, on the
  open set `U'` where `K'` is lisse, so `F'_η̄ = 𝓗⁻¹(K'_η̄)`. This is the degree `−1` cohomology
  of the generic stalk complex, which matches the codomain in the Lean statement. Laumon does not spell out the injectivity. The usual reason is that, for perverse
  `F`, the cohomology sheaf `𝓗⁻¹F` has no nonzero section supported on a closed point. Hence its
  sections over the strict henselization at `s̄` inject into the sections at the geometric
  generic point. The module states this property and does not prove it.

- `PerverseFiniteTraitVanishingDegreeReductionStatement`: the implication from
  `PerverseFiniteTraitSpecializationInjectiveStatement` to
  `PerverseFiniteTraitVanishingDegreeStatement`. The conclusion says that, for perverse `F`, the
  cohomology `pointStalkCohomology` at `s̄` of the vanishing cycles of the pulled-back complex
  vanishes in every degree `n ≠ −1`.

## Mathematical background

In (2.3.2), Laumon uses the long exact cohomology sequence of the triangle
`F_s̄ ⟶ Ψ(F)_s̄ ⟶ Φ(F)_s̄ ⟶`. For perverse `F`, the stalk `F_s̄` has cohomology only in degrees
`−1` and `0`. The nearby stalk `Ψ(F)_s̄` has the cohomology of the geometric generic stalk, which
lies only in degree `−1`. Together with the injectivity in degree `−1`, the exact sequence leaves
only degree `−1` for `Φ(F)_s̄`. The implication
`PerverseFiniteTraitVanishingDegreeReductionStatement` is this bookkeeping. The injectivity is
the geometric input.
