# Matching sections and the two orthogonal components

`OuterFactors` allows an intertwiner with either component sign between
an orthogonal section and a torus cocycle composed with an elliptic lift.
The sign is the argument of the dual action in `OrthogonalSection.Intertwines`.
This provides a factorization criterion for the full orthogonal conjugacy
class, including classes which split into two special orthogonal classes.

The first part identifies the discriminant. Any matrix realization of the
standard action has determinant `complexSign χ`. Indeed its degree agrees
with the standard degree, and `orthogonalParity` applies to the change of
basis from `toGL`. For a section matching the even projected trace of a
discrete real sum, choose angular factors, then a compact torus cocycle with
the orthogonal standard class by `exists_lift` in `ProductRealTorusCompare`.
The determinant calculation `lift_det_even` gives the character
`realMark (pairSign s)`. At $j$ this forces $\chi(j)=(-1)^{m+1}$, since
the identity trace gives $s.\mathrm{NO}=2(m+1)$. These two conditions also
suffice by `Discrete.exists_matching_section` in `ProductRealOrthogonalTrace`.

For a fixed matching section, `MatchesOrthogonal.iff_intertwines` tests a
second section by a transporter with either sign. In one direction the
projected character is common to both standard actions, so character
rigidity gives a change of basis. In the other direction a change of basis
preserves admissibility and the character. The second part of
`orthogonalParity` translates between the linear and orthogonal transporters.

For an elliptic composition this test and `composed_matches_iff` yield
`outerFactors_iff`. A weight cocycle therefore works exactly for a signed
exponent of the required spectrum, by injectivity of `torusBase`.
`MatchesOrthogonal.uniform` supplies one injective outer-equivariant lift
for this equivalence at every exponent. When the section is stable and its
dual centralizer is finite, `factors_iff_spectrum` gives the same test for
special orthogonal conjugacy. The full comparison requires neither hypothesis.
