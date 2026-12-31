# Constant terms at intermediate fixed centers

`LeviRootCoordinates.shiftArc` constructs a sequence for recovering constant
terms on the split center. The local field has characteristic zero and its
residue characteristic $p$ exceeds the number of roots in the ambient row,
counted before projection onto the center. There is no separate lower bound
on $p$.

The construction applies `LeviIntegralDual` to obtain an integral cocharacter
$w$ and a nonzero integer $d$ such that every character in the arrangement
pairs with $w$ to give $d$ times a $p$-adic unit. The parameter in `ScaledArc`
accounts for $d$, including its valuation. This gives an admissible sequence
tending to one and polynomial evaluation along it for each logarithmic germ.
Uniqueness along this sequence separates constants.

For `InvariantCut.separates_of_bound`, the row is the image of the absolute
roots under restriction. Its cardinality is at most the absolute root count,
which is assumed bounded by the dimension in `ExponentialBound`. This one
estimate applies to the cut and to every cut above it.

`CenterInduction.arcFamily` takes just the separation property on the smaller
center in addition to the induction data. The map of tori is given by the
integral restriction matrix. Translation commutes with induction to the
intermediate Levi by hypothesis. Transitivity gives the required formula
at every larger Levi. `arcImages` groups the roots by their restricted
characters, including zero when it occurs. `arc_coefficient_eq` applies the
signed basis formula to identify the induced coefficient with
`smallerCoefficient` on the complementary flat.

These are derived constructions for the descent of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196,
and II.1.7 (9)–(11), pp. 202–203, under the arithmetic bound motivated by
I.6.1 (Hyp), p. 157. The application to central shifts is motivated by
II.4.6–8, pp. 306–309. This argument concerns separation and the induced
family. It does not establish the centralizer root formulas or the geometric
induction data.
