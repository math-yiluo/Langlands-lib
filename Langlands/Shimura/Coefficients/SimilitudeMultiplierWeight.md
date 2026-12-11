# The Weil weight of a similitude multiplier

Let \(g\) be a similitude in a nonzero finite-dimensional complex algebra with involution \(\tau\), and let \(m\) be its multiplier. Suppose a polynomial annihilates \(g\) and its roots have Weil weight one. The involution reverses multiplication and fixes scalars, so the same polynomial annihilates \(\tau(g)\).

`isWeilNumber_multiplier_of_aeval` chooses an eigenvector of left multiplication by \(g\) with eigenvalue \(t\). Since \(\tau(g)=m g^{-1}\), this vector has eigenvalue \(m/t\) for left multiplication by \(\tau(g)\). Both eigenvalues are roots of the polynomial. Their product \(m\) has Weil weight two.

`AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_similitude_of_multiplier_weight` uses a square root \(s\) of \(q/m\) to rescale a semisimple similitude of multiplier weight two to one with multiplier \(q\). The root \(s\) has weight zero. The faithful operator scales by \(s\), preserving its eigenvalue weights and semisimplicity. The coefficient operator scales by \(s^w\) by the scalar character. Applying the weight calculation with multiplier \(q\) and dividing by \(s^w\) gives weight \(w\) for the original coefficient operator.
