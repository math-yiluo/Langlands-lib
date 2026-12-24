# Line mass and independence of the plane chart

For a rational symmetric level $a$ of an involution $\sigma$,
`IsFrameAdjoint.frameLineMass` evaluates the product of the real and finite
line measures on `frameLineDomain σ a`, the chosen fundamental domain for
left translation by the rational line isometries. The definition uses only
the line data from `HermitianLineVolume`.

`IsFrameAdjoint.planeMass_eq_line` gives the same extended nonnegative real
number for `planeMass` whenever the factors are Haar measures. This applies
to any diagonal realization of the adjoint and any parameter $b$ whose trace
$b+\theta(b)$ is the distinguished diagonal entry. In particular, two such
realizations of the same line data give equal masses.

The proof uses `map_frameLineDiagonal_linePlaneEquiv` from
`HermitianPlaneQuotient`. The isomorphism carries the rational subgroup
onto the rational plane stabilizer subgroup. Pull back the Borel fundamental
domain on the plane side. Existence and uniqueness of a translating element
follow from the subgroup equality and injectivity of the isomorphism.
The product Haar measure assigns the same mass to this pullback as to the
chosen line domain by `IsFundamentalDomain.measure_eq`. No cancellation
or bound on either mass is needed.
