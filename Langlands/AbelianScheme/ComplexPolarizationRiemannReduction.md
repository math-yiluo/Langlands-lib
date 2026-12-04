# Complex polarizations from the analytic Weil-form statements

This module proves that `ComplexPolarizationRiemannStatement` follows from two
analytic propositions about complex abelian schemes:

- `ComplexAmpleWeilFormStatement`: there is one sign `σ = ± 1` such that the
  Mumford homomorphism of every ample line bundle has its finite Weil values
  computed, with the sign `σ`, by the integral form of a positive Riemann form
  (`IsComplexWeilForm`, module `ComplexWeilForm`);
- `ComplexRiemannFormRealizationStatement`: every positive Riemann form on the
  period lattice computes, with the sign `1` or `-1`, the finite Weil values of
  the Mumford homomorphism of some ample line bundle.

**`ComplexPolarizationRiemannReductionStatement`** is the implication

    ComplexAmpleWeilFormStatement → ComplexRiemannFormRealizationStatement →
      ComplexPolarizationRiemannStatement

and `complexPolarizationRiemannReduction` proves it. The module proves neither
analytic proposition, so it does not prove `ComplexPolarizationRiemannStatement`
by itself. Everything else used is proved in the Library: the description of
polarizations over `ℂ` as Mumford maps of ample bundles, the nondegeneracy of
the finite Weil pairing, and the separatedness and continuity of complex points.

## Mathematical content

Over `ℂ`, a polarization is the same as the Mumford homomorphism
`φ_L : a ↦ t_a^* L ⊗ L⁻¹` of an ample line bundle `L`. The finite Weil values
`e_n(exp(x / n), λ(exp(y / n)))` determine `λ`, and with a fixed sign
`σ = ± 1` an integral form computing them is unique. A positive Riemann form is
determined by its integral form, and the negative of a positive form is never
positive on a nonzero space. Together these make
`λ ↦ (the Riemann form computing the Weil values of λ with sign σ)` a
bijection from polarizations to positive Riemann forms. This is the comparison
in J. S. Milne, *Abelian Varieties* (1986, author revision 2022), §16,
Example 16.3, printed pp. 30–31, and D. Mumford, *Abelian Varieties* (1970),
§24, p. 237, with the analytic steps isolated in the two premises.

## The Lean proof

### Roots of unity and uniqueness of Weil forms

`complex_exp_two_pi_I_int_div` rewrites `exp(2πi ε / n)` as
`exp(2πi / n) ^ ε`. `eq_of_forall_complex_exp_zpow_eq` shows that integers `a`
and `b` with `exp(2πi / n) ^ a = exp(2πi / n) ^ b` for every `n > 0` are equal:
`exp(2πi / n)` is a primitive `n`-th root of unity (`Complex.isPrimitiveRoot_exp`),
so `n ∣ a - b` for every `n`, and taking `n = |a - b| + 1` forces `a = b`.

`IsComplexWeilForm.sign_mul_eq` applies this to two Weil forms `E`, `E'` of
one homomorphism with signs `σ`, `τ`, giving `σ E(x, y) = τ E'(x, y)`.
`IsComplexWeilForm.unique` concludes `E = E'` when `σ = τ = ± 1`.

### Riemann forms and their integral forms

`ComplexRiemannForm.realForm_eq` shows that the real form of a Riemann form is
the only real bilinear form extending its integral form: a `ℤ`-basis of the full
lattice is an `ℝ`-basis of `(Fin d → ℂ)` (`Module.Basis.ofZLatticeBasis`), and
`LinearMap.BilinForm.ext_basis` compares the forms on it. Hence
`ComplexRiemannForm.ext_integralForm`: two Riemann forms with the same integral
form are equal. `ComplexRiemannForm.integralForm_eq_of_neg` shows that if
`R'.integralForm = −R.integralForm`, then the two integral forms agree. On a
nonzero space this case cannot occur: the real forms would satisfy
`R.realForm = −R'.realForm`, and positivity of both at a nonzero vector `x` is a
contradiction. On the zero space both integral forms vanish.

### The homomorphism is determined by its Weil values

`levelMap_eq_of_complexPolarizationWeilValue_eq`: if `λ` and `μ` have the same
finite Weil values at level `n`, then `λ` and `μ` agree on every point
`exp(y / n)` with `y` a period. The values are read in `ℂ` through
`Scheme.ΓSpecIso`, which is injective. Bilinearity of
`finiteWeilLevelBilinearMap` and surjectivity of `u.periodTorsionMap`
(`ComplexExponential.periodTorsionMap_surjective`) show that the pairing of
every `n`-torsion point with the difference of the two images vanishes. The
right-hand nondegeneracy of `geometricFiniteWeilNondegeneracy` over the field
`ℂ` (with `relativeFiniteWeilTransition` and the identity base point) then
gives the equality of the torsion images.

`eq_of_complexPolarizationWeilValue_eq`: equal Weil values at all levels give
`λ = μ`. The set of vectors `v` with `n • v` in the period lattice for some
`n > 0` is dense (`dense_setOf_natCast_smul_mem`). For a lattice basis `b`,
`k⁻¹ • ZSpan.floor b (k • v)` approximates `v` within `k⁻¹ ∑ ‖b i‖`
(`ZSpan.norm_fract_le`). The maps `v ↦ λ(exp v)` and `v ↦ μ(exp v)` are
continuous (`continuous_complexPointMap`, from
`continuous_rationalSchemePointMap` and the continuity of `u.exp`). They take
values in a Hausdorff space (`complexPoints_t2Space`, from
`t2Space_schemePointTopology` transported along
`rationalSchemePointHomeomorph`). They agree on the dense set, so they agree
everywhere (`Continuous.ext_on`). Since `u.exp` is surjective, `λ` and `μ` agree
on complex points, and `complexPointMap_injective'` gives `λ = μ`. That lemma
uses that `A` is reduced (`isReduced_of_smooth_over_field`) and
`GroupScheme.hom_ext_rationalPoints`. `IsComplexWeilForm.injective` states the
result for two homomorphisms with one Weil form and one sign.

### Polarizations and ample line bundles over `ℂ`

`exists_isAmple_eq_lineBundleMumford`: every polarization `λ` is
`lineBundleMumford P A W L` for an ample `L`. The diagonal pullback
`D = (1, λ)^* P` of the Poincaré bundle is ample over a field
(`DualWitness.diagonalBundle_isAmple_overField`). `polarizationDiagonalMumford`
with `lineBundleMumford_parameterMap_eq` gives `φ_D = 2 λ`, so `2 λ` has an ample
Mumford presentation (`hasAmpleMumfordPresentation_lineBundleMumford`). Division
by `2` over the algebraically closed field `ℂ`
(`algebraicallyClosedFieldPolarizationDivision`) gives an ample `L` whose
Mumford parameter map is that of `λ`, and `DualWitness.parameterMap_injective`
gives `λ = φ_L`.

`isPolarization_lineBundleMumford_of_isAmple`: conversely `φ_L` is a
polarization for ample `L`. This follows from `isPolarization_of_nsmul_mumford`
with multiplier `1`, using `fieldBaseChangeAmple` for ampleness on geometric
fibres.

### Assembly

`complexPolarizationRiemannAt_of` proves `ComplexPolarizationRiemannAt` with
sign `σ` for one complex abelian scheme from the two premises for it. For a
polarization `λ`, write `λ = φ_L` with `L` ample. The first premise gives a
positive Riemann form computing the Weil values of `λ` with sign `σ`; choose one
and call it `e λ`. Injectivity of `e` is `IsComplexWeilForm.injective`. For
surjectivity, take a positive Riemann form `R`. The second premise gives an ample
`L` and a sign `τ = ± 1` for which `R` is a Weil form of `φ_L`, and `φ_L` is a
polarization. Comparing `R` with `e(φ_L)` by
`IsComplexWeilForm.sign_mul_eq`: if `σ = τ`, the integral forms agree. If
`σ = −τ`, then `R.integralForm = −(e(φ_L)).integralForm`, and
`ComplexRiemannForm.integralForm_eq_of_neg` again makes them agree. In both
cases `ComplexRiemannForm.ext_integralForm` gives `e(φ_L) = R`. The bijection
is `Equiv.ofBijective e`, and its Weil formula holds by the choice of `e`.

`complexPolarizationRiemannReduction` takes `σ` from
`ComplexAmpleWeilFormStatement` as the sign `ε` of the target. Given the target's
explicit premises, it forms `P : PolarizedFiniteLevel.Prerequisites` from them
together with the Library theorems `dualAbelianBaseChange` and
`polarizationBaseChange`. It forms the dual presentation
`W := ⟨hA, geometry, MA, evaluation⟩`, so that `W.dual P` is the target's dual
`DA`. It then applies `complexPolarizationRiemannAt_of`.

## Sources

- J. S. Milne, *Abelian Varieties* (1986, author revision 2022), literature ID
  `milne-abelian-varieties-1986-author-2022`, §16, Example 16.3, printed
  pp. 30–31: over `ℂ`, the class `E^λ ∈ H²(A^an, ℤ)` of `λ ∈ NS(A)` is a
  nondegenerate Riemann form exactly when `λ` is ample, and the Weil pairing is
  `ζ^{−E^λ}`.
- D. Mumford, *Abelian Varieties* (1970), literature ID
  `mumford-abelian-varieties-full-scan`, §24, Theorem 1 and the following
  computation, printed p. 237 (PDF p. 123):
  `ē_n(π(u/n), φ_L π(v/n)) = (e^{2πi/n})^{−E(u, v)}`.

The reduction is derived: it isolates the analytic input of these sources in
the two premises. The remaining steps above are proved in Lean from the
Library.
