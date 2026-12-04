# The coordinate reflection of a punctured end and of the line

The module `Langlands.Correspondence.Laumon.PuncturedEndReflectionSquare`, namespace
`Langlands.Henniart.Laumon`, compares the coordinate reflection `a'` of a punctured end trait
(`puncturedEndReflection k e`, module `Langlands.Correspondence.Laumon.LocalFourierInverse`) with
the reflection `a : x ↦ -x` of the affine line (`fourierNegation k`, module
`Langlands.Correspondence.Laumon.FourierRealization`) through the map
`ε = puncturedEndToLine k e : Spec (endField k) → 𝔸¹_k` of the punctured trait at the end `e` to
the line (module `Langlands.Correspondence.Laumon.Traits`). It also shows that `a'` is an
involution.

Both facts are elementary and are used without comment by G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), in (2.5.6), p. 169, where the reflection `a` of the line is restricted to the punctured
traits at the ends. The map `ε` sends the coordinate `x` of the line to `endLineCoordinate k e`,
which is `t` or `t⁻¹` for the uniformizer `t` of the end; `a'` fixes the constants and sends `t`
to `-t`, hence `t^{±1}` to `-t^{±1}`.

It imports `Langlands.Correspondence.Laumon.LocalFourierInverse` and
`Langlands.Correspondence.Laumon.FourierRealization`.

## Contents

`k` is a field and `e : FourierEnd` an end.

**Points of the line.** For a ring map `φ : k →+* R` and `r : R`:

- `specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_over`: the point `x = r` of `𝔸¹_k` with
  values in `R` (the spectrum of `eval₂RingHom φ r` followed by
  `affineLine.isoSpecPolynomial`) lies over `Spec.map φ`.
- `specMap_appTop_ΓSpecIso_inv` in `EndBaseChange` describes how global sections of `Spec.map f` act on the image of `x` under
  `Scheme.ΓSpecIso` as `f`.
- `specMap_eval₂RingHom_comp_isoSpecPolynomial_inv_appTop_coord`: the coordinate of the line
  pulls back to `r` along the point `x = r`.

**The reflection of the end field.**

- `endFieldReflection_coe`: the reflection of the end field (`endFieldReflection`) extends that
  of the end ring (`endRingReflection`).
- `endFieldReflection_comp_constants`: it fixes the constants `k`.
- `endFieldReflection_endUniformizer`: it sends the uniformizer `t` to `-t`.
- `endFieldReflection_endLineCoordinate`: it sends the coordinate `x = t^{±1}` of the line to
  `-x` (for the ends at infinity, `(-t)⁻¹ = -t⁻¹`).
- `endFieldReflection_apply_apply`: it is an involution, because its inverse is again the
  extension of the reflection of the end ring (`IsFractionRing.ringEquivOfRingEquiv_symm`), and
  that reflection is its own inverse.

**The punctured end.**

- `puncturedEndReflection_comp_self : a' ≫ a' = 𝟙`, from `endFieldReflection_apply_apply`
  (with its `reassoc` form).
- `puncturedEndReflection_comp_puncturedEndToLine` (**the reflection square**):
  `a' ≫ ε = ε ≫ a`. Maps to `𝔸¹_k = AffineSpace PUnit (Spec k)` are equal when they agree over
  `Spec k` and on the coordinate (`AffineSpace.hom_ext`). Over `Spec k`, both sides are the
  structure map, because `a'` fixes the constants and `a` lies over `Spec k`
  (`AffineSpace.neg_over`). On the coordinate, `a` pulls `x` back to `-x`
  (`AffineSpace.neg_appTop_coord`), so the left side pulls `x` back to the reflection of
  `endLineCoordinate k e` and the right side to its negative; these agree by
  `endFieldReflection_endLineCoordinate`. The `reassoc` form is also stated.
- `puncturedEndReflection_comp_puncturedEndToLine_comp_fourierNegation : a' ≫ ε ≫ a = ε`, from
  the square and the involution.
