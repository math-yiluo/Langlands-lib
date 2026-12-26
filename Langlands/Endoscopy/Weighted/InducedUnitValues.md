# The smaller center from the pointwise unit values

The specialization to a Levi center in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196, and II.1.7,
pp. 199–203, motivates this reduction. It combines `FixedInducedFamily`,
`InducedOrbitRows` and `UnitIntegralGraph`. The calculation with distinct
characters and the organization of the pointwise assumptions are internal.

## The coefficient before choosing an expansion

Fix an invariant cut, an intermediate Levi $L$, and integral bases $b,c$
for the character lattices of the original and smaller centers. Write $U_R$
for the relative space of the Levi $R$. For a distribution $\gamma$ the row
provides a finite indexed list of characters. `restrictedList` filters it to
$R$ and takes the image under restriction to $L$ by the matrix of $b,c$.
`restrictIndex` gives the map to this set. Coincident restrictions have one
index and zero is retained if present.

For real multipliers $d$ indexed by integral characters on the smaller
center, `smallerCoefficient` is the signed moment `onFlat` for
$U_R\cap U_L^\perp$. The vectors are given by `combine` in basis $c$, and
the weights are the single logarithms multiplied by $d$. The signed basis
identity `signedBasis` proves that this is precisely the value of the
restricted basis sum in `CenterInduction.coefficient_eq`, independent of
any chosen expansion of the distribution induced to $L$.

## Three families of point formulas

`InductionRows.induced_of_points` assumes the dense constant term and
translation comparisons of `Stages` and a test and label motion. The
class spaces are locally compact, totally disconnected and Hausdorff,
and the orbital characters are unitary. Let $\gamma$ be geometric at the
class $x$. For an upper Levi $H$ the hypotheses are as follows.

* On the translated source class in general position, the orbit values
  give the paired parabolic formulas `orbitRows` whenever $R\le H$ and
  the determinant for $R,L,B$ is nonzero.
* On the image in $R$ of the class translated from the smaller center,
  the slice data `UnitData` hold in general position for $L\le R\le H$.
* On the original image of $x$ in $L$, the orbit values belong to
  `Stages.pointValues` for the above coefficients. Thus the family of
  translated and induced values on the interval $[L,H]$, paired with the
  unshifted value, comes from a single moving integral as specified in
  `unitIntegralPairs`. The upper induction maps here are the transposes
  of the given constant terms.

The field has characteristic zero. The hypotheses include `ExponentialBound`,
the bound on the number of absolute roots by the dimension parameter,
residue characteristic greater than five, `LeviSeparationStatement`,
`TwistedRootRestrictionStatement` and `CentralizerRootData` for the explicit
restriction map on the interval.

`exists_center` supplies a finite expansion and identifies its operations.
The first two point formulas give the paired span and sliced families by
`pair_shift` and `sliced`. For each summand the last point formula and
`mem_span_unitIntegralPairs_iff` give both membership in the simultaneous
span and the limit of the weighted sum. Replacing the sum on the subtype
by the filtered sum yields the last input of `CenterInduction.inducedOrbits`.
The conclusion is `FlatData.InducedOrbits`. This argument leaves the three
point formulas and the centralizer comparisons as hypotheses.
