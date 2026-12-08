# The complex-power multiplier twist of automorphic forms

Lean module: `Langlands.Shimura.Unitary.MultiplierCpowTwist`.

Let `D` be central simple unitary data with similitude group `GG`, multiplier `ν`, and
`GG(𝔸) = GG(ℝ) × GG(𝔸_f)` (`D.AdelicPoints`). For a complex number `s` the function
`p ↦ |ν(p)|_𝔸^{s/2}` is a character of `GG(𝔸)`. It is trivial on `GG(ℚ)` by the product formula,
and it is trivial on an open subgroup of `GG(𝔸_f)`. In the archimedean variable it is smooth.
Multiplying automorphic forms by this character is the usual way to change their central
character on the identity component `A_G(ℝ)⁰` of the split centre, which here is the group of
positive real scalars. The module extends the integral powers of
`Langlands.Shimura.Unitary.ClozelAutomorphicMultiplierTwist` (`clozelMultiplierTwistAutomorphicForms`)
to complex exponents, and it adds the comparison of central-character spaces.

All results are in the namespace `Langlands.Shimura.CentralSimpleUnitaryData`, under the
hypotheses of that file together with `[IsScalarTower ℚ F A]`.

## The norm and its complex powers

* `multiplierNorm p : ℝ`: the positive real `√|ν(p)|_𝔸`, the value of
  `clozelMultiplierNormOnPoints 1`. Lemmas: `multiplierNorm_pos`, `multiplierNorm_mul`,
  `multiplierNorm_one`, `multiplierNorm_real` (on `(g, 1)` it is `√|ν(g)|`),
  `exists_open_finite_multiplierNorm`, `multiplierNorm_rationalDiagonal` (it is `1` on `GG(ℚ)`).
* `multiplierCpowOnPoints s : D.AdelicPoints →* ℂˣ`, with value `(multiplierNorm p : ℂ) ^ s`
  (`multiplierCpowOnPoints_apply`). It is trivial on `GG(ℚ)`
  (`multiplierCpowOnPoints_rationalDiagonal`) and on an open subgroup of `GG(𝔸_f)`
  (`exists_open_finite_multiplierCpowOnPoints`). It is additive in the exponent:
  `multiplierCpowOnPoints_add` and `multiplierCpowOnPoints_zero`.

## Smoothness and the differential

* `isSmoothReal_multiplierCpowOnPoints`: `g ↦ |ν(g)|^{s/2}` is smooth on `GG(ℝ)`. In linear
  coordinates `y` of `ℝ ⊗_ℚ A`, the quadratic function `t(y) = ℓ(y · y^*)` recovers the
  multiplier, where `ℓ` is a linear form with `ℓ(1) = 1`. The local model is then
  `exp (s · log √|t(y)|)` on the open set `t ≠ 0`.
* `multiplierCpowTwistSmooth s`: pointwise multiplication by the character, as a linear
  endomorphism of the smooth functions.
* `multiplierCpowLieCharacter C s`: the linear form `X ↦ (s/2) · ν₀(X)` on `𝔤_ℂ`. Here `ν₀` is the
  multiplier coordinate of the complex chart. It vanishes on brackets
  (`multiplierCpowLieCharacter_lie`).
* `hasDerivAt_multiplierCpowOnPoints_exp`: along `t ↦ exp(tX)` the character equals
  `exp(t · ν₀(X)/2 · s)`, so its derivative at `0` is `multiplierCpowLieCharacter C s (1 ⊗ X)`.
* `smoothLie_multiplierCpowTwistSmooth` (product rule): `R(X)(η f) = η · (R(X) f + λ(X) f)`.

## Automorphic forms

* `multiplierCpowEnvelopingShift C s`: the algebra automorphism of `U(𝔤_ℂ)` sending `X` to
  `X + λ(X)`. It is built from `UniversalEnvelopingAlgebra.lift`, with inverse the shift by `-λ`.
  `envelopingAction_multiplierCpowTwistSmooth` extends the product rule to all of `U(𝔤_ℂ)`.
  The shift maps the centre to itself, so twisting preserves finiteness under the centre.
* `smoothTranslation_multiplierCpowTwistSmooth`: `R(p)(η f) = η · (η(p) R(p) f)`.
* `multiplierCpowTwistAutomorphicForms C s`: the twist preserves the automorphic forms. The
  proof checks each defining property in turn:
  - left `GG(ℚ)`-invariance, since `η` is trivial on `GG(ℚ)`;
  - invariance under a compact open subgroup, intersecting with the open subgroup on which `η`
    is trivial;
  - `K_∞`-finiteness, since the twist maps the orbit span of `f` onto a space containing the
    orbit span of `η f`;
  - finiteness under the centre of `U(𝔤_ℂ)`, by the enveloping shift.
* Compatibility with the actions on automorphic forms:
  - `multiplierCpowTwistAutomorphicForms_kAction`: `k · (η f) = η(k, 1) · η (k · f)` for
    `k ∈ K_∞`;
  - `multiplierCpowTwistAutomorphicForms_finiteAction`: `h · (η f) = η(1, h) · η (h · f)` for
    `h ∈ GG(𝔸_f)`;
  - `multiplierCpowTwistAutomorphicForms_lie`: `X · (η f) = η (X · f + λ(X) f)` for `X ∈ 𝔤_ℂ`.
* Composition: `multiplierCpowTwistAutomorphicForms_add` (the twist by `s` after the twist by
  `t` is the twist by `s + t`) and `multiplierCpowTwistAutomorphicForms_zero`.

## Characters of the positive real scalars

* `positiveRealCpow s`: the character `r ↦ r^s` of `KottwitzReal.positiveRealScalars`, with
  `positiveRealCpow_neg_mul`.
* `multiplierCpowOnPoints_positiveRealScalarStabilizer`: on the real scalar point `r`, the
  twist takes the value `r^s`, because `ν(r) = r²`.
* `multiplierCpowCharacterTwist C s χ χ' hχ`: suppose `χ' r = χ r · r^s` for all `r`. Then
  multiplication by `|ν|_𝔸^{s/2}` is a linear isomorphism
  `automorphicCharacterForms C (positiveRealScalarStabilizer C) χ ≃ₗ[ℂ] … χ'`, and the twist
  by `-s` is its inverse. Its relations with the restricted actions are
  `multiplierCpowCharacterTwist_kAction`, `multiplierCpowCharacterTwist_lie` and
  `multiplierCpowCharacterTwist_finiteAction`. They are the three relations above, restricted
  to the character spaces.
* `exists_positiveRealCpow_of_ne_bot`: if the space of automorphic forms of character `χ₀` on
  the positive real scalars is nonzero, then `χ₀ = positiveRealCpow s` for some `s : ℂ`.
  *Proof.* Choose a form `f` and a point `p` with `f p ≠ 0`. For `r > 0`,
  `f(p₁ · r, p₂) = χ₀(r) f(p)`. In linear coordinates the real coordinate of `p₁ · r` is `r`
  times that of `p₁` (`realElement_mul_scalarPoint`). So, near each `r₀`, `χ₀(r)` equals
  `F(r · v) / f(p)`, where `F` is a smooth local model of `f(·, p₂)`. Hence `χ₀` is continuous
  on `(0, ∞)`. `Langlands.Analysis.exists_eq_cpow_of_continuous` then writes it as a complex
  power.
