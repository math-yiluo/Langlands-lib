# The Petersson form on automorphic forms with a positive real central character

Let `χ` be a character of the positive real scalars `ℝ_{>0}`, and let
`V_χ = D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ`
be the automorphic forms of the Harris similitude group `G` on which
`ℝ_{>0}` acts through `χ`. `G(𝔸)¹ ⊆ G(ℝ) × G(𝔸_f)` is the kernel of the
adelic absolute value of the multiplier, and `Γ₁ = G(ℚ)` is the discrete
subgroup of rational points (module
`HarrisTaylorCMAdelicNormOneQuotient`). This module restricts forms to
`G(𝔸)¹` and integrates over `G(ℚ) \ G(𝔸)¹`. The result is a definite
sesquilinear form on `V_χ` on which `G(𝔸_f)` acts by similitudes.

The construction is the Petersson inner product
`⟨f, g⟩ = ∫ f · conj g` over `Z(𝔸) G(ℚ) \ G(𝔸)` for forms with a
unitary central character (Borel and Jacquet, *Automorphic forms and
automorphic representations*, Corvallis 1979, part 1, §4.6, printed
pp. 196–197, the space `L²(G(F) \ G(A))_χ`). Here `χ` need not be
unitary. Instead of dividing by the centre, the forms are restricted
to `G(𝔸)¹`, which meets `ℝ_{>0}` trivially. The finite-adelic group
then acts by similitudes rather than isometries.

## Forms as functions on `G(ℝ) × G(𝔸_f)`

- `cmHarrisAdelicFormValue χ f p`: the value of `f` at the adelic point
  with real matrix coordinate `p.1` (`cmHarrisRealPoint`) and
  finite-adelic component `p.2`.
- `continuous_cmHarrisAdelicFormValue`: this function is continuous. It
  is smooth in the real variable (`smoothFunctions_isSmoothIn`) and
  invariant under a compact open subgroup in the finite-adelic variable.
- `cmHarrisAdelicFormValue_diagonal_mul`: it is left invariant under the
  rational points.
- `cmHarrisAdelicFormValue_scalar`: right multiplication of the real
  component by a positive real scalar `r` multiplies the value by
  `χ(r)`.
- `cmHarrisAdelicFormValue_finiteAction`: the finite-adelic action is
  right translation in the finite-adelic component.
- `cmHarrisAdelicNormalize_mem`: multiplying the real component of `p`
  by the scalar `cmHarrisAdelicNormRoot p = N(p)^{-1/2}` moves `p` into
  `G(𝔸)¹`. The scalar is positive (`cmHarrisAdelicNormRoot_mem`).
- `cmHarrisAdelicForm_ext`: two forms in `V_χ` that agree on `G(𝔸)¹`
  are equal, because every point is a point of `G(𝔸)¹` times a positive
  real scalar, which acts through the nonzero values of `χ`.

## The quotient and its measure

- `cmHarrisNormOneQuotientFunction`: the linear map sending `f` to the
  continuous function it induces on `G(ℚ) \ G(𝔸)¹`. It is injective
  (`cmHarrisNormOneQuotientFunction_injective`).
- `cmHarrisNormOneQuotientFunction_finiteAction`: for `h ∈ G(𝔸_f)`, put
  `r = ‖ν(h)‖_f^{-1/2}` and `w = (r, h) ∈ G(𝔸)¹`. Then
  `h · f = χ(r)⁻¹ · (f ∘ R_w)`, where `R_w` is right translation by `w`
  on the quotient.
- `cmHarrisNormOneQuotientMeasure`: the quotient of a Haar measure of
  `G(𝔸)¹` on `G(ℚ) \ G(𝔸)¹` (`LeftCosetSpace.haarQuotientMeasure`). It
  is positive on open sets.

The remaining results assume that the quotient `G(ℚ) \ G(𝔸)¹` is
compact. For a division algebra this is
`compactSpace_cmHarrisAdelicNormOneQuotient`.

- The quotient measure is finite
  (`cmHarrisNormOneQuotientMeasure_isFiniteMeasure`).
- `cmHarrisNormOneQuotientMeasure_rightTranslate`: right translations
  preserve it. A locally compact group with a discrete subgroup of
  compact quotient is unimodular
  (`compactDiscreteQuotientHaarRightInvariant`), so the Haar measure of
  `G(𝔸)¹` is right invariant.
- `cmHarrisNormOneL2`: the class of the restriction in
  `L²(G(ℚ) \ G(𝔸)¹)`. It is injective, because a continuous function
  that vanishes almost everywhere for a measure positive on open sets
  vanishes (`cmHarrisNormOneL2_injective`).
  `cmHarrisNormOneL2_finiteAction` is the `L²` form of the translation
  formula above, with the measure-preserving composition
  `Lp.compMeasurePreservingₗᵢ`.

## The Petersson form

`cmHarrisPeterssonForm χ f g = ⟪L²(g), L²(f)⟫ = ∫ f · conj g`, linear
in `f` and conjugate-linear in `g`
(`cmHarrisPeterssonForm_apply`).

- `cmHarrisPeterssonForm_definite`: `B f f = 0` implies `f = 0`. This
  follows from definiteness of the `L²` inner product and injectivity
  of `cmHarrisNormOneL2`.
- `cmHarrisPeterssonForm_finiteAction`: for `h ∈ G(𝔸_f)`,
  `B (h f) (h g) = conj(χ(r)⁻¹) · χ(r)⁻¹ · B f g` with
  `r = ‖ν(h)‖_f^{-1/2}`. This follows from the translation formula, the
  sesquilinearity of the inner product and the fact that composition
  with the measure-preserving `R_w` is an isometry of `L²`.
