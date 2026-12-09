# Real slice Haar density

The real slice of a finite-dimensional simple rational algebra with involution
has a positive Haar density at the identity relative to its regular trace
pairing. This density determines the Haar measure on that slice.

The proof transports Haar measure to `realSliceUnits`. An exponential box of
positive half-width there is the exponential of a coordinate ball in the
supremum norm. Its inverse image under `realSliceUnitsEquiv` is the set tested
by `HasSliceTraceDensity`. The matrix of `realSkewTraceForm` is the Gram matrix
in the limit formula. Its nondegeneracy and the exponential density theorem for
linear Lie groups give existence and positivity. Taking limits in one basis
gives uniqueness of the density scale, and Haar uniqueness for the exponential
normalization gives uniqueness of the measure.
