# Logarithmic height growth of the weighted tempered character

`HarrisNormOneRegularTemperedCharacterGrowthStatement` bounds the
norm of a regular tempered character multiplied by the square root of
the absolute Weyl discriminant. For a Haar measure and a representation
with central character \(\chi^{-1}\), the bound is \(B(1+\log H)^N\) with
\(B>0\) and \(N\) a nonnegative integer. Here \(H\) is the squared
Hilbert–Schmidt height at the distinguished real place.
`harrisNormOneTemperedCharacterGrowth` gives the corresponding bound on
the whole norm-one group, where the Weyl discriminant vanishes at points
outside the regular locus.

The multiplier-one Cartan cover reduces the regular locus in that
component to the bounded-angle elliptic and positive split families.
The uniform Cartan bounds control these families. Multiplier minus one
forces rank two and a single real place. The translated Cartan cover and
its uniform bound then give an estimate for all nonnegative split
parameters in that component.

Conjugacy preserves the regular character and the Weyl discriminant. For
each split representative, the diagonal in Witt coordinates at the
distinguished place is a normal complex matrix conjugate to the original
matrix. Its first diagonal entry has modulus \(e^t\).
`harrisCartanHeightBound` therefore gives \(e^{2t}\le n H\). Since
\(H\ge 1\) and \(t\ge 0\), this implies
\(1+t\le (1+\log n)(1+\log H)\). Taking the maximum of the split degrees
and adding the resulting constants and one give a common bound with
positive constant.
