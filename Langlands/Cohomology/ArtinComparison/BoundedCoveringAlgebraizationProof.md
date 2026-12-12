# Algebraizing a finite covering by bounded holomorphic functions

Let \(X\) be the complement of a strict normal crossings divisor in a smooth
proper complex scheme \(R\). Suppose a surjective covering of \(X(\mathbb C)\)
has finite fibres and its bounded holomorphic functions form a locally free
module of finite rank on \(R(\mathbb C)\). Then the covering is homeomorphic
over \(X(\mathbb C)\) to the complex points of a finite étale \(X\)-scheme.

The proof of `locallyFreeBoundedFunctionsAlgebraization` applies
`locallyFreeBoundedFunctionsAlgebraization_of_properGAGA` to
`properFiniteLocallyFreeGAGA`. This implements the algebraization step in
SGA 1, Exposé XII, Théorème 5.1, step c). Proper GAGA algebraizes the
finite locally free analytic algebra on \(R\). After restriction to \(X\),
the comparison of fibres identifies each complex fibre algebra with the
algebra of functions on the corresponding finite covering fibre. These split
fibres give étaleness, and the point comparison yields the homeomorphism
commuting with the two projections to \(X(\mathbb C)\).
