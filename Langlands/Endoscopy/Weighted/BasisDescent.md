# Descent on measured rational orbits

The extension by linearity in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.5.1, pp. 119–120 and II.1.5,
pp. 194–196 allows one to use a basis of geometric distributions. This
module applies the basis in `OrbitalBasis` to the unit germ calculation
of `IntervalDescent`, including its intermediate Levi tests. The shifted
sum is the one in II.1.2, pp. 185–187.

## Generators

`PointMeasures.hasValues_basic` associates to a point with trivial
stabilizer character the chosen representative of its rational orbit.
`hasValues_of_representatives` translates the measure back to the point.
Thus the range of `basicValue` gives values over every class. It need not
contain every normalization of an orbital distribution.

`WeightedDescent.descent_of_basis` assumes that this range is the
specified generator set of the descent diagram. Its span is the geometric
subspace by `span_basicValue` for a unitary character. The translated
representatives belong to the same span by the motion of classes and
`PointMeasures.translated`. The original and induced formulas at these
representatives therefore provide `UnitOrbits`. The deformation theorem
gives the expansion on the whole geometric subspace, with constant term
the unshifted ordinary value.

## Intervals and changes of index

`BasisIntervals` records unitarity on the source and induced spaces, the
generator condition, the normalized original sums and the intermediate
`IntervalTests` at the representatives. `descent_of_basic_intervals`
uses separation to obtain moving values and applies `induced_of_intervals`
to each intermediate Levi. The root restriction, separation, arithmetic
bounds and point motion are explicit hypotheses.

`BasisIntervals.chartDescent` applies the result with a motion having the
prescribed labels, chart and central homomorphism. Injectivity of the
chart identifies the two pullbacks of tests. Surjectivity onto the test
quotient then identifies their dual maps, and `changeTranslation`
transports the intermediate tests. The resulting `ChartDescent` can be
used on either side of `OrbitalShifts.compare_subsets` with the requisite
inclusions of character sets. This reduction does not construct the
interval tests or prove the strongly regular identity.
