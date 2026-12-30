# Continuation of an inclusion between operator fractions

`IntertwinerFraction.compare_values` compares the fractions in
`StandardIntertwining` after applying fixed linear maps to the source
and target and allowing a constant scalar. It uses the topology of
pointwise convergence in `IntertwinerFraction.Continues`.

An integral basis of the full lattice gives an additive logarithm for
each complex character, by independent choices on the basis. Given
characters \(z,w\), exponentiate \(t\) times a logarithm of \(w/z\)
and multiply by \(z\). This joins the characters at \(t=0,1\) and every
monomial is entire in \(t\). The identity theorem then propagates a
local equality to the entire twist torus for expressions holomorphic on
such curves. In particular a Laurent denominator that is nonzero
somewhere has a nonzero value in every neighborhood.

For the inclusion identity, clear the two scalar denominators and apply
the identity theorem vector by vector. Division recovers the identity
at every twist where both denominators are nonzero. The assertion makes
no comparison between totalized values at a zero of either denominator.
