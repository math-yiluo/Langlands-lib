# Shifting a Casimir multiplier by `Ω - w`

Module: `Langlands.Representation.RealReductive.CasimirMultiplierShift`, namespace
`Langlands.RealReductive.CasimirMultiplier`.

A Casimir multiplier (`CasimirMultiplier`, module `CasimirMultiplier`) is an even smooth
profile `h : ℝ → ℂ` supported in `[-r, r]`, `r ≥ 0` the radius. Its transform is
`H_h(z) = ∫ h(x) e^{z^{1/2} x} dx` (`CasimirMultiplier.transform`, principal square root).
This module shows that multiplying the transform by a polynomial in `z` keeps it the
transform of a multiplier of the same radius. In clause (M1) of
`KFiniteMultiplierStatement`, `H_h(χ(Ω))` is the scalar by which the multiplier of `h` acts on
a module with infinitesimal character `χ`. Multiplying by `z - w` thus corresponds to
composing with `Ω - w`.

## Main results

- `integral_deriv_mul_cexp hp hpc s`: for `p : ℝ → ℂ` continuously differentiable with
  compact support, `∫ p'(x) e^{s x} dx = -s ∫ p(x) e^{s x} dx` (integration by parts; the
  boundary terms vanish).
- `integral_deriv_deriv_mul_cexp hp hpc s`: for `p` smooth with compact support,
  `∫ p''(x) e^{s x} dx = s² ∫ p(x) e^{s x} dx`.
- `support_deriv_subset_Icc`, `hasCompactSupport_profile`: derivatives keep the support in
  `[-r, r]`; profiles have compact support.
- `shift α w`: the multiplier with profile `h'' - w h` and the same radius as `α`. It is
  again even, smooth and supported in `[-r, r]`. `shift_radius` records the radius.
- `transform_shift α w z`: `(α.shift w).transform z = (z - w) * α.transform z`. With
  `s = z^{1/2}` we have `s² = z` (`sq_cpow_half`), so the second integration by parts gives
  `∫ h'' e^{s x} dx = z ∫ h e^{s x} dx`.
- `shiftList α l`: shifts by the elements of the list `l`, one after another.
  `shiftList_radius` records that the radius does not change.
- `transform_shiftList α l z`:
  `(α.shiftList l).transform z = (l.map fun w => z - w).prod * α.transform z`.

## Use

To build Euler–Poincaré functions, the module `EulerPoincareFunctionReductionProof` shifts
a multiplier with transform `1` at an eigenvalue `wᵢ` of the Casimir operator by all the
other eigenvalues. The resulting transform vanishes at the other eigenvalues and interpolates
in the Lagrange way at `wᵢ`.
