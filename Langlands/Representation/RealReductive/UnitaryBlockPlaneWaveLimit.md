# The unitary block collision limit on localized plane waves

`unitaryBlockTraceCollisionMass` is the product over the eigenvalue blocks of
the trace-normalized singleton identity coefficients. The coefficient of an
empty product is one.

The plane-wave factorization in `UnitaryBlockPlaneWaves` gives a separated
test. The collision derivative on this test is the product of the singleton
collision derivatives by `UnitaryBlockOrbitalProducts`. The angle projections
send the regular neighborhood filter at zero to the corresponding regular
neighborhood filters of the singleton spaces. The singleton identity limit
in `UnitaryLieIdentityLimit` thus applies to every factor, since the singleton
measures have trace density one. The value at zero of each localized wave is
one, so taking the finite product of the limits gives
`tendsto_unitaryBlockCollisionDerivative_planeWave`.
