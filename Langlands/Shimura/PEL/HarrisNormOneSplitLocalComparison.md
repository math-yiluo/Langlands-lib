# Local comparison of split Cartan profiles and translated characters

`HarrisNormOneSplitLocalComparisonStatement` takes a full-dimensional,
injectively parametrized commuting exponential family on the Harris norm-one
group, with a fixed translate commuting with the Lie parameters. A split ray
adds to its first coordinate. In a common complex matrix basis, the ray has
integral exponential weights and the time-zero points have continuous
eigenvalue functions of the remaining coordinates. The profile multiplies a
function invariant under norm-one conjugacy of regular points by the product
of complex Vandermonde determinants. The parameter domain is an open set of
phases whose entire positive rays are regular semisimple.

At each phase in that set, the statement supplies a fixed group point and
local coordinate shifts. In the joint limit at infinite time and near that
group point, the shifts tend to zero in time and to the chosen phase.
Eventually the shifted profile equals the translated function times
the exponential of the sum of pairwise maximum weights and a factor with a
nonzero joint limit.

The proof applies `harrisNormOneCartanShift` to the time-zero point using
regularity at time one. The shift in that theorem is continuous at inverse
exponential parameter zero. The same regularity implies distinct eigenvalue
coefficients for equal weights, by
`isRegularSemisimple_iff_injective_normOneDiagonal`. All coefficients are
nonzero by invertibility. Thus `vandermondeLeadingTerm` applies to the
profile. The time shift adds a factor that tends to one to its leading term.
Conjugacy identifies the function evaluated at the shifted Cartan point with
its value at the translated group point.
