# Inserting a finite test

`smoothLeftTests` is the subspace of smooth adelic test functions with finite left orbit span for the specified subgroup at infinity. Its alternative description in `smoothLeftTests_iff` uses the fact that left finiteness in the library already includes compact support and an open stabilizer on the finite side.

`exists_finiteInsert` constructs a single test in this subspace that realizes insertion against every continuous scalar coefficient. Given a continuous map $j$ into the finite adelic group and a locally constant compactly supported scalar weight $f$, the test is the integral of the functions
$$
g\longmapsto f(x)u(j(x)^{-1}g),
$$
where the finite component is implicitly embedded in the full group. The measure on the parameter space is finite on compact sets. The intended application takes the map from a single finite place.

The proof conjugates the open left stabilizer and uses commutation with infinite translations to keep the left orbit span finite dimensional. Right invariance and smoothness of the slices persist. The translated test depends locally constantly on the finite element by the original open stabilizer. Hence the weighted integral is a finite sum in the test space, defined by `AlgebraicIntegral.integral`. Pairing with any continuous coefficient is linear and thus commutes with this sum. Left invariance of Haar measure moves the translation to the coefficient and removes the inverse.
