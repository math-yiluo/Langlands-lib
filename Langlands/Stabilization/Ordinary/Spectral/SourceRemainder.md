# Geometric vanishing on a spectral remainder

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 62–63 and 71–73, distinguishes parabolic components from elliptic
ones by cuspidality and uses the single-zero condition on elliptic
components in Corollary 5.2. Here the label set `s` is allowed and `P`
is designated parabolic. The goal at one free height is to control the
window on the difference of these two sets, as required by
`SourceTori.partCover` and `SourceTori.partNullCover`.

## At an auxiliary place

If `s ⊆ P`, the transform of a test on the remainder vanishes at every
parameter. This does not require injectivity of the transform on tests.
Such a test belongs to every singleton window at its height. Given an
`OrbitalSpectrum` there, the Fourier formula for each orbital functional
has zero integrand. `OrbitalSpectrum.mem_of_zero` and `sourceRemainder_aux`
therefore give membership in the submodule `D` used in that spectrum.
For `SourceLaurentFamily.orbitalSpectrum` this is the double-zero space.

## On the other windows

`SourceParabolicDensity` is an approximation hypothesis on the tests
compact modulo the prescribed central subgroup with its fixed character.
For each proper source Levi and each common regular point, the orbital
evaluation on the compact representative lies in the pointwise closure of
the span of the full spectral rows with labels in `P`. For a test on the
remainder these rows vanish. Thus the compact representative belongs to
`sourceCuspidalTests`.

`sourceCuspidal_of_representative` lifts this conclusion to every slice.
For a common regular point use the height section to choose a central
shift. `translate_common_regular` realizes the shifted point in the same
proper Levi. Its orbital integral on the representative is zero.
`SourceCentre.section_row` and equivariance of ordinary rows then give
vanishing at the original point after cancelling a nonzero central
character value. `sourceCuspidalTests_slices` gives the assertion.

In characteristic zero, `SourceInducedRows` requires the translated basis
distributions with parabolic labels to lie in `EpsilonBound.induced`
for the given descent laws. By `sourceCuspidalTests_eq_coannihilator`
these distributions vanish on the invariant class of every such slice.
`sourceZero_of_representative` and `sourceRemainder_zero` give the required
single-zero condition in `SourceCentre.zeroTests`. The density and
inducedness hypotheses are separate from these deductions.
