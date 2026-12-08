# Proof of the pole statement for completed Hecke L-functions

Module `Langlands.Global.Factors.HeckeCompletedLFunctionPoles`.

**Theorem** `Langlands.Global.heckeCompletedLFunctionPoles_proof :
HeckeCompletedLFunctionPolesStatement.{u}`. It proves exactly the statement
`Langlands.Global.HeckeCompletedLFunctionPolesStatement` of
`Langlands.Global.Factors.HeckeCompletedLFunctionPolesStatement`. Let `χ` be a Hecke character of
a number field `K`, `Λ` a function with `χ.IsCompletedLFunction Λ`, and `s₀ ∈ ℂ`. If
`χ ‖·‖^{s₀}` is the trivial character or the idele norm, there is `c` holomorphic at `s₀` with
`c(s₀) ≠ 0` and `(s - s₀) Λ(s) = c(s)` near `s₀` wherever `Λ` is holomorphic. Otherwise there
is `c` holomorphic at `s₀` with `Λ(s) = c(s)` near `s₀` wherever `Λ` is holomorphic.

This is Hecke's theorem on the poles of his L-functions, in the form of J. Tate, *Fourier
analysis in number fields and Hecke's zeta-functions* (1950), Main Theorem 4.4.1, printed in
Cassels–Fröhlich, *Algebraic Number Theory* (1967); see also E. Hecke, *Eine neue Art von
Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen II*, Math. Z. 6 (1920).

## Auxiliary results

Namespace `Langlands.Global.HeckePoles`:

- `poles_of_germ`: if `h` is holomorphic at `s₀`, `(s - s₀) Λ(s) = h(s)` for `s ≠ s₀` near `s₀`,
  and `h(s₀) ≠ 0 ↔ P ∨ Q`, then `Λ` satisfies the two conclusions of the statement with
  conditions `P` and `Q`.
- `twist_eq_norm_iff`: `χ(x) ‖x‖^s = ‖x‖` for every idele `x` if and only if
  `χ(x) ‖x‖^{s - 1} = 1` for every idele `x`.
- `inv_twist_eq_one_iff`: `χ⁻¹(x) ‖x‖^{1 - s} = 1` for every idele `x` if and only if
  `χ(x) ‖x‖^{s - 1} = 1` for every idele `x`.
- `scalingExponent_inv`: for presentations `dR, dC` of the archimedean components of `χ` and
  `dR', dC'` of those of `χ⁻¹`, `scalingExponent dR' dC' = -scalingExponent dR dC`.

## Proof

Write `n = [K : ℚ]`. The hypothesis `χ.IsCompletedLFunction Λ` gives the meromorphy of `Λ`,
presentations `dR`, `dC` of the archimedean components of `χ`, and, on a right half-plane, the
identity between the Euler product over the finite places and `Λ` times the product of the
archimedean factor denominators. Let `e = scalingExponent dR dC`.

**Case `e + n (s₀ - 1) ≠ 0`.** `HeckePoles.exists_sub_mul_eventuallyEq` (module
`Langlands.Global.Hecke.HeckeLocalPoles`) gives `h` holomorphic at `s₀` with
`(s - s₀) Λ(s) = h(s)` off `s₀` near `s₀`, and `h(s₀) ≠ 0` exactly when `χ ‖·‖^{s₀}` is trivial.
`χ ‖·‖^{s₀}` is not the idele norm: otherwise `χ ‖·‖^{s₀ - 1}` would be trivial
(`twist_eq_norm_iff`), and `scalingExponent_add_eq_zero_of_trivial` would give
`e + n (s₀ - 1) = 0`. So `h(s₀) ≠ 0` exactly when one of the two conditions holds, and
`poles_of_germ` concludes.

**Case `e + n (s₀ - 1) = 0`.** Then `χ ‖·‖^{s₀}` is not trivial, since triviality would give
`e + n s₀ = 0` and hence `n = 0`. Apply the global functional equation
`heckeGlobalFunctionalEquation_proof` with the standard additive character
`standardGlobalAdditiveCharacter K`, which is trivial on `K` and nontrivial
(`CuspidalWhittaker.exists_adelicCharacter_ne_one`). Use the local data of `localData` and the
same presentations `dR`, `dC`, together with presentations `dR'`, `dC'` of `χ⁻¹`. It gives
meromorphic `Λ₁`, `Λ^∨` with Euler products for `χ` and `χ⁻¹`, a finite set `S`, and
`Λ₁(s) = ε(s) Λ^∨(1 - s)` for `s` outside a discrete set, where
`ε(s) = (∏_{v ∈ S} ε_v(s)) · ε_∞(s)` is differentiable (`finiteEpsilon_differentiable`,
`RealCharacterData.differentiable_epsilon`, `ComplexCharacterData.differentiable_epsilon`) and
nowhere zero.

- `Λ = Λ₁` off `s₀` near `s₀`: both Euler products converge to the same limit for `Re s` large,
  and the product of the archimedean denominators does not vanish there, since its product with
  the archimedean zeta integral is the nowhere-vanishing `E(s)` of `exists_archimedeanZeta`. The
  identity theorem `eventuallyEq_nhdsNE_of_eq_of_lt_re` then applies.
- `Λ₁(s) = ε(s) Λ^∨(1 - s)` off `s₀` near `s₀`, because the punctured neighbourhood filter is
  finer than the codiscrete filter (`nhdsNE_le_codiscrete`).
- At `1 - s₀`, the exponent condition holds for `χ⁻¹`: by `scalingExponent_inv`,
  `scalingExponent dR' dC' + n ((1 - s₀) - 1) = -(e + n s₀) = -n ≠ 0`. So
  `exists_sub_mul_eventuallyEq` for `χ⁻¹` gives `h'` holomorphic at `1 - s₀` with
  `(t - (1 - s₀)) Λ^∨(t) = h'(t)` off `1 - s₀` near `1 - s₀`, and `h'(1 - s₀) ≠ 0` exactly
  when `χ⁻¹ ‖·‖^{1 - s₀}` is trivial.

Composing with `s ↦ 1 - s`, `(s - s₀) Λ(s) = -ε(s) h'(1 - s)` off `s₀` near `s₀`. The right side
is holomorphic at `s₀`, and since `ε(s₀) ≠ 0` it is nonzero at `s₀` exactly when
`χ⁻¹ ‖·‖^{1 - s₀}` is trivial. By `inv_twist_eq_one_iff` and `twist_eq_norm_iff`, this holds
exactly when `χ ‖·‖^{s₀}` is the idele norm. `poles_of_germ` concludes.
