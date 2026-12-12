# Normalized shrinking Casimir profiles

`CasimirMultiplier.normalizeAt α w` multiplies the profile of `α` by
`(α.transform w)⁻¹` and keeps its radius. The transform identity
`CasimirMultiplier.transform_normalizeAt` follows by pulling the constant
factor through the Bochner integral. If the original transform at `w` is
nonzero, the new transform at `w` is one.

`CasimirMultiplier.exists_normalized_shrinkingProfiles` proves that for any
`w : ℂ` one can choose a sequence with transform one at `w` and radii tending to
zero. Integration of any continuous `F : ℝ → ℂ` against these profiles tends to
`F 0`.

The proof uses the mass-one even `ContDiffBump` profiles centered at zero with
outer radius `1 / (j + 1)` and half that inner radius. Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous`, applied to
`t ↦ F (-t)` at zero, gives concentration. Applied to
`t ↦ exp (w ^ (1 / 2 : ℂ) * t)`, it shows that the unnormalized transforms at
`w` tend to one. The proof passes to a tail where these transforms are nonzero.
Their inverses tend to one, so scaling preserves concentration.

This construction uses the Fourier–Laplace transform of `CasimirMultiplier`.
It provides the time-profile normalization in (M4) of
`KFiniteMultiplierStatement`.
