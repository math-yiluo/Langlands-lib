# A measured chart at a stable parabolic

Suppose twisted conjugation by a rational point $y$ preserves the rational
points of the parabolic of a given pair. The parabolic is smooth, connected
and affine. Rational point detection for closed subgroup inclusions over a
local field therefore identifies its range with the one transported by the
scheme automorphism at $y$. This places $y$ in the twisted parabolic normalizer.

The parabolic-pair origin theorem gives an origin preserving the Levi as well.
The parabolic coset criterion shows that its ratio with $y$ lies in the given
parabolic. For that origin use the invariant cocharacter of the Levi space
and its dynamic centralizer identification. The coordinate construction of
`PrimitiveLevi` retains the exact defining parabolic and uses the given Levi
group. Equip the resulting chart with the restricted measures as in
`EllipticLeviProof`. This proves `chart_of_stable`, including the dimension
identity and the origin coset needed for lifting the discrepancy to the orbit
stabilizer.
