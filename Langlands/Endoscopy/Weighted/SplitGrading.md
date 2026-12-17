# Grading the base field for a split toral chart

For a local field $F$, a `FieldFrame k F` gives a uniformizer $\pi$ and
an isomorphism from its residue field to the finite field $k$.
`FieldFrame.splitGrading` constructs `GradedField F k` using these choices.
It is the base field version of the depth and leading term coordinates in
Waldspurger, *Endoscopie et changement de caractéristique, intégrales
orbitales pondérées*, §§6.1–2, pp. 1795–1796.

`splitVal` is `FML.ord F` followed by the inclusion of the integers in
the rationals, with infinity mapped to infinity. `splitPiece F r` consists
of the elements of valuation at least $r$. For $x$ in this additive group,
`splitReduce` takes the residue in the given coordinates of
$$
  x\pi^{-\lfloor r\rfloor}.
$$
This element is integral. Indeed `ord_uniformizer_zpow` computes the order of
every integral power of the chosen uniformizer, separately for nonnegative
and negative exponents. For a finite order $m\geq r$ the scaled order is
$m-\lfloor r\rfloor\geq 0$. The residue vanishes precisely when this number
is strictly positive, equivalently $m>r$. The case $x=0$ follows from the
infinite order convention. Thus a nonintegral depth has zero graded piece.
Every finite order has denominator one, prime to the residue characteristic.
This construction uses the base field alone and requires no tame splitting
extension.
