# Integral regular elements in a parabolic chamber

`exists_integralParabolicChamberPoint` gives a point of the open positive
chamber whose values on the restricted roots are integers. The result
includes the zero weight wherever its weight space is nonzero.

An integral weight basis of the split component has integral left
multiplication weights. If \(X\) is a nonzero vector of restricted root
weight \(\alpha\), left multiplication by \(X\) sends a left
multiplication weight \(n\) for the split basis element \(H\) to weight
\(n+\alpha(H)\). The integer weight spaces span the algebra, and
multiplication by \(X\) is nonzero. Thus \(\alpha(H)\) is an integer.
Rational coordinates in the integral basis give a point in the open
chamber by density. Clearing denominators by a positive integer keeps
the point in the chamber and makes its root values integral.

Such a point gives the integral adjoint grading for the finiteness
theorem `parabolicCenterProjectionFinite`. This is a choice of regular
element for the parabolic projection used in Langlands, *On the
classification of irreducible representations of real algebraic groups*
(1973), §4, equations (4.6)–(4.8) in the UBC typesetting.
