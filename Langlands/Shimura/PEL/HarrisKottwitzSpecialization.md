# Smooth proper cohomology comparison for the Harris Lefschetz calculation

Kottwitz uses the cohomology of a smooth proper integral model to express the
Hecke–Frobenius trace on the geometric generic fibre using its special fibre in
§5 of *On the λ-adic representations associated to some simple Shimura
varieties* (Invent. Math. 108, 1992).

For a smooth proper scheme over a strictly henselian local ring, the coefficient
sheaf here is finite locally constant after the universe lift and is killed by
a nonzero integer invertible on the base. The theorem
`bijective_cohomologyPullback_app_of_smooth_of_isProper` makes pullback to any
separably closed geometric point an isomorphism in every degree. The definition
`geometricFibreCohomologyIso` uses that bijection and then applies a supplied
identification of the fibre coefficients. The definition
`geometricSpecializationIso` inverts the first fibre isomorphism and composes
with the second, giving the comparison from the geometric generic fibre to the
geometric special fibre when those fibres are chosen.

The square identity for cohomology pullbacks follows by composing along each
route using `cohomologyPullbackWithCoefficients_comp`, transporting along the
equality of scheme maps, and applying the equality of the resulting
coefficient morphisms.
