# Rational chambers from a common compact subgroup

`ChamberSystem.toRationalChambers` constructs `RationalChambers L e R a`
over a nonarchimedean local field of characteristic zero. It uses a
`ChamberSystem` for a `ChamberFrame` of the source Levi `L` and any additive
identification `e` of its twisted height image with a full lattice. The
construction is derived from the two structures and `sourceChartNormalization`.
In particular the system already supplies the compact subgroup, its
factorizations and the wall inequality in the full Levi flat.

For a parabolic with radical \(U\), contraction by a central Levi point
shows that Levi conjugation preserves \(U\). If \(u i(m) w\) lies in the
compact subgroup \(K\), with both \(u,w\) in \(U\), its \(n\)-th power
has the form \(i(m^n)y_n\) with \(y_n\) in \(U\). The product embedding
of the Levi and radical has compact preimage of \(K\). On this preimage
the Levi height takes only finitely many values, since invariant characters
separate heights and the twisted height is locally constant. The values
\(n H(m)\) therefore force \(H(m)=0\). This is `height_zero`.

Choose a Levi component of each factorization \(g=i(m)uk\). Comparing
two such factorizations gives \(u^{-1}i(m^{-1}m')u'\in K\). In a single
chamber `height_zero` makes the component height independent of the choice.
In adjacent chambers the wall hypothesis makes the difference a nonnegative
multiple of the prescribed simple root. Subtracting the orthogonal projection
onto the common root kernel preserves this difference, since a restricted
root is perpendicular to that kernel.

The normalized source charts have the original inclusion and origin,
the indicated radicals and the common compact subgroup. Composing the
parabolic isomorphisms from normalization and coverage proves coverage
for these charts. The relative heights just constructed give the Arthur
heights, while `ChamberFrame.realize` supplies the full linear coordinates.
Its values on actual heights transfer regularity, signs and contraction
from the system to the rational chambers.
