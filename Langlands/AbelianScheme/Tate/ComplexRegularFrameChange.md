# Changes of regular period frames

This module records how the period data of a complex abelian scheme with a
regular rational action change when the regular frame changes.

- `regularFrameMulRight g f` precomposes a regular frame with right
  multiplication by a unit `g` of `D`; `exists_eq_regularFrameMulRight` shows
  that any two regular frames differ in this way. The realized complex
  structure is conjugated by `g` (`realRegularPeriodHom_mulRight`), the
  normalized form is pulled back along right multiplication
  (`normalizedRegularForm_mulRight`), and the frame unit is multiplied on the
  right by `g⁻¹` (`periodFrameUnit_mulRight`). `periodFrameUnit_eq_of_apply_one`
  determines a frame unit by the value of the Tate frame at `1`, and
  `periodFrameUnit_of_mul_right` treats right multiplication of the Tate frame.
- For an equivariant rational isomorphism `e : A ≅ B` (in the rational
  isogeny category), `periodModuleIso` identifies the rational period modules,
  and `regularFrameMap` transports a regular frame along `e`. The transported
  frame realizes the same complex structure (`realRegularPeriodHom_map`), its
  adelic frame is the finite-adelic Tate map of `e` after the original frame
  (`adelicRegularPeriodFrame_map`), and transporting both the regular frame and
  the Tate frame leaves the frame unit unchanged (`periodFrameUnit_map`).

Together these describe how the data attached to a point depend on choices.
A change of regular frame by `g ∈ D^×` conjugates the complex structure by
`g`, pulls the normalized form back along right multiplication by `g` and
multiplies the frame unit on the right by `g⁻¹`. Transporting the regular
frame and the Tate frame along an equivariant rational isomorphism preserves
the complex structure and the frame unit. The normalized form is not
invariant: it is bilinear in the regular frame and depends on the Riemann
form. For example, multiplication by `2`, with the polarization and the
Riemann form kept fixed, transports `f` to `2f` and replaces the normalized
form `N` by `4N`. Invariance of the period class, with such a positive
rational multiple of the form allowed, is `classOf_eq_of_weilFrames` in
`HarrisWeilPeriodClasses`. This matches the description of complex points in
R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. AMS
5 (1992), §5, p. 390, and §8, pp. 398–400, where points are classified up
to isogeny and polarizations up to a scalar.
