# Imaginary sectors on Cartans of the next split rank

This gives a criterion for the chamber comparison in Mœglin–Waldspurger,
vol. 1, I.5.2, proof of (3), pp. 122–123, for ordinary connected real
groups. The hypotheses on higher split rank Cartans use their own
imaginary sectors, independently of the choice of a Cayley wall.

For a measured Cartan `Source` with base point $y$ on the rho cover,
`imaginaryWalls` uses the forms $\operatorname{Im}\beta$ from positive
imaginary roots whose characters are one at $y$. The forms act on the
Cartan Lie algebra of the zero group. They are nonzero by restriction of
roots. For any two distinct such roots `exists_independent_rootComponent`
supplies an independent component of the second root. Its real part
vanishes identically, so the independent component must be its imaginary
part. `imaginary_regular_iff` uses the exponential character equation to
identify the complement of the walls near zero with the inverse image
of the imaginary regular set.

`Source.Charted` requires a regular value identity for each nonempty
sector of this arrangement. Each sector has an outside chart and a linear
coordinate map, both fixed for the family of tests. The scalar may depend
on the test.

`Wall.OnRay.imaginary_regular` shows that the direction of a transformed
exponential ray is regular for the imaginary arrangement. Indeed,
sufficiently small positive points on the ray are imaginary regular by
the wall condition. Pulling back to the Lie algebra and using linearity
gives the claim. Apply `Wall.exists_branch` on the sector containing the
direction to obtain a branch and the value formula on the split side.

`Source.Coordinates.across_of_charted` consequently gives `Across` for
smooth source sector expressions of a family of Schwartz functions with
a common nonzero source scalar for each test. Besides those source
identities it assumes `Charted` for all measured Cartans of split rank
one higher above the same group element, with the same Iwasawa coordinates
and group measure. It constructs the transformed part of `Expansion` as
above and applies `Expansion.across`.
