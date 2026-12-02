# Smoothness and surjectivity of the Abel difference map

The theorem `curveAbelDifferenceSmooth` proves
`CurveAbelDifferenceSmoothStatement` with \(d_0 = 2g-1\), where \(g\) is the
arithmetic genus and the subtraction is in the natural numbers.

Over an algebraically closed field, the proof tests smoothness at the
closed points of the Hilbert product. At a pair \((D,E)\), a tangent vector
in the target is represented by a degree-zero line-bundle class over the
dual numbers. Its restriction is the class \([D]-[E]\). Pull \(E\) back
from the field and tensor the target class with the Abel class of this
constant divisor. The resulting line bundle restricts to
\(\mathcal O(D)\), so `CurveAbelDifference.exists_hilbertLift` supplies a
lift of \(D\) with that Abel class. The difference of the two lifted
divisors gives the prescribed target tangent vector. The rational
tangent criterion then gives smoothness.

The Hilbert product is nonempty and proper, and the degree-zero Picard
scheme is proper and connected. The image of the Abel difference map is
closed by properness and open by smoothness, hence it is the entire
Picard scheme.

For an arbitrary field, the Hilbert and Picard representations are
transported to an algebraic closure. The comparison in
`CurveAbelDifferenceBaseChange` identifies the transported Abel
difference map with the base change of the original map. The arithmetic
genus is invariant under field extension. Smoothness descends along the
faithfully flat and quasi-compact projection from the base-changed Picard
scheme, and surjectivity follows from surjectivity over the algebraic
closure.

The degree bound and the tangent argument come from Milne's discussion
of the Abel map in *Jacobian varieties*, Remark 5.6(c). The Lean proof
applies the section-lifting argument directly to the Abel difference
map by keeping the second divisor fixed. [Milne, *Jacobian varieties*](https://www.jmilne.org/math/xnotes/JVs.pdf#page=19)
