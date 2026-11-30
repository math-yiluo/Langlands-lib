# The compactly supported cohomology of a nontrivial Artin–Schreier line

This module proves `ArtinSchreierLineCompactCohomologyVanishingReductionStatement` of the module
`AffineLineCompactCohomology` (theorem `artinSchreierLineCompactCohomologyVanishingReduction`,
through `artinSchreierLineCompactCohomologyVanishing_of`). The statement says that the comparison
`ArithmeticArtinSchreierWeilComparisonStatement` of the module `FourierRealization` implies
`ArtinSchreierLineCompactCohomologyVanishingStatement`. That comparison relates the arithmetic
Artin–Schreier lines to the Weil Artin–Schreier sheaves of weil-conjectures. The conclusion is
`RΓ_c(A_k̄, Lψ(x)) = 0` for `ψ ≠ 1`, computed with `affineTraceLineCompactification` (Laumon
1987, (1.1.3.4), p. 139; SGA 4½, *Sommes trig.* Théorème 2.7* for `𝔾_a`). The only axioms used
are `propext`, `Classical.choice` and `Quot.sound`.

Notation: `k` is a finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ`,
`A = affineLine k` with coordinate `x`, and `ψ ≠ 1` an additive character.

## The Weil side

- **`weilLine ψ`** is the Weil sheaf `artinSchreierOf ψ (1 · x) ⊗ ℚ̄_ℓ` on `A`: the tensor product
  of a lisse Weil sheaf with the constant sheaf.
- **`isZero_weil_derivedLowerShriek_weilLine`**: `RΓ_c(A, weilLine ψ) = 0` as a Weil complex on
  `Spec k`. weil-conjectures' `WeilComplex.isZero_derivedLowerShriek_tensorLisse_artinSchreierOf_upperStar`
  applies to the trivial line bundle `𝔸¹ ⟶ Spec k`, with fibre coordinate the identity, the unit
  `1` and the constant complex. Pulling back the constant complex
  (`WeilComplex.upperStarAdicConstantIso`) and tensoring a sheaf in degree `0`
  (`WeilComplex.tensorLisseToComplexIso`) identify that object with `weilLine ψ` in degree `0`.
- `weilLineFactor ψ` is the factor `artinSchreierOf ψ (1 · x)`, and `homOfSection_coord_line` says
  that the coordinate defines the identity of `A`.
- **`nonempty_weilLine_iso`**: `weilLine ψ ≅ artinSchreier ψ 1`. The tensor product with the
  constant sheaf is the bidual (`WeilSheaf.nonempty_iso_dual_dual`). Since `1 · x = x`, the factor
  is the pullback of `artinSchreier ψ 1` along the identity.

## The arithmetic side

- `linearFunction_one`: `linearFunction k 1` is the coordinate `x`.
- `boundedConstructible_artinSchreierLine`: `artinSchreierLine k ℓ ψ` in degree `0` is bounded
  constructible, being locally free (weil-conjectures' `condensedArtinSchreierSheafOf_lisse_tensor_inv`).
- **`artinSchreierLineCompactCohomologyVanishing_of`**. The comparison statement for `a = 1`,
  composed with `nonempty_weilLine_iso`, identifies the condensed model of `weilLine ψ` with the
  geometric fibre of `Lψ(x)` with its Frobenius structure. weil-conjectures'
  `WeilComplex.toCondensedHomologySheafDerivedLowerShriekIso` then identifies, in each degree `j`,
  two objects:
  - the condensed model of the Weil cohomology sheaf `𝓗ʲ(RΓ_c(A, weilLine ψ))`, which is zero;
  - the geometric fibre of `Hʲ(Rf_! Lψ(x))`, for the compactification
    `WeilComplex.structureMorphismCompactification` of `A ⟶ Spec k`.

  A module on `Spec k` with zero geometric fibre is zero
  (`isZero_of_isZero_geometricFiberWeilLowerStar`, module `GeometricFiberVanishing`). So all
  cohomology sheaves of `Rf_! Lψ(x)` vanish, and `Rf_! Lψ(x) = 0`
  (`DerivedCategory.isZero_of_forall_isZero_homology`). Finally the compact support pushforward
  does not depend on the compactification for bounded constructible complexes
  (`boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl` and
  `boundedConstructibleLowerShriekOfCompactificationCompatibility`). This gives the vanishing
  for `affineTraceLineCompactification`.
