# Proof of the Fourier and tempered comparisons

`compactSpectral` proves `CompactSpectralStatement`. The two parts use the
algebraic conclusions of `compactComparison` in `CompactComparisonProof`.

## Integration

On the linear representative of a compact class, the defining equation for
`compactInvariant` is the initial weighted character minus a finite sum of
proper Levi contributions. Neither the representative nor the maps applied to
it depend on the spectral variable. `contour_sub_sum` multiplies this difference
by the common exponential, preserves integrability and computes its integral by
linearity and finite summation. Well-founded induction over the Levi order now
shows that taking the Fourier coefficient commutes with the compact recursion.
The input on the coefficient side is the restriction of the ordinary coefficient
to compact tests. The comparison of the two recursions gives the stated sum.

## Continuation

The same equation and induction prove meromorphy for the compact character,
using closure of meromorphic germs under subtraction and finite sums. At real
parameters the trace calculation of `compactComparison` identifies its values.

`meromorphic_eq_of_real` compares two meromorphic functions agreeing on the
real line. The inclusion of the real line maps a punctured neighborhood filter
at zero to a filter converging to zero through nonzero complex points. The
difference therefore vanishes frequently there. Isolation of zeros gives an
identically zero germ on the punctured neighborhood. Its meromorphic order is
infinite, and connectedness propagates infinite order throughout the plane.
This proves equality on punctured neighborhoods at every point. Continuity
of both functions at a point then gives equality at the point itself.
