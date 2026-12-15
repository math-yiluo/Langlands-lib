# Assembling local stable norms

`similitudeNormFibreExistence` first applies `similitudeFiniteNormalization`.
Outside a finite set the twisted sum is one. Some orbital integral is then
nonzero, so the unit test is nonzero somewhere on the corresponding twisted
orbit. This point belongs to the level and is still in the norm fibre by
invariance under twisted conjugation.

To pass from local to adelic points, choose each finite component inside
the level whenever possible. `SimilitudeTensorLevel.exists_of_level` shows
that arbitrary families of level points arise in the finite adelic group.
Indeed, the projection of the compact product level is closed and contains
every truncation of the family to finitely many places. The truncations
converge coordinatewise to the family itself. `exists_of_eventually_level`
then uses adelic gluing to allow finitely many exceptional components and
any prescribed infinite component.

For the infinite component, use `similitudeRealCyclicChart` and put the
ordinary point in coordinate zero and the identity elsewhere. In each
coordinate the ordered product contains the ordinary point exactly once,
so the norm is the diagonal point. Project this equality to each infinite
place. Finally `similitudePositiveCentreNorm` puts the assembled adele in
the norm-one subgroup because the rational parameter belongs to it. The
reverse implication follows by projecting an adelic solution.
