# From the identity limit to regular Cartan moments

`Langlands.RealReductive.CuspidalRegularMomentReductionStatement R` is the
implication from `CuspidalIdentityLimitStatement R` to
`CuspidalRegularMomentStatement R`. The first part uses the vanishing of the
cusp space in the absence of compact Cartans. In the connected case the target
requires a regular Harish-Chandra parameter and a function satisfying its
character formula with nonzero moment for the specified Cartan and measures.

This implication isolates the Fourier argument in Wallach, *Real Reductive
Groups I* (1988), §7.6.1, p. 255, §7.7.2, p. 260, and §8.7.3, p. 325.
The identity limit involves a derivative in each positive coroot direction.
This motivates detecting a frequency off all the root hyperplanes. The
formulation uses a half-sum shift of ordinary characters and the full
conjugation integral in `cartanMoment`. The conclusion only asks for the
character formula on regular compact Cartan elements, so no representation
with that character is part of this implication.
