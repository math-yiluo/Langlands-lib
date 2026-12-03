# Rational cochain models for compactly supported cohomology on the geometric fibre

`finrank_geometricCompactRationalModel` takes an integral bounded
constructible complex on the geometric fibre of a separated finite-type
scheme over a finite field of characteristic different from the prime
`ℓ`. The integral coefficients are the integers of a finite subextension
of `PadicAlgCl ℓ`. An isomorphism identifies its
rationalization with the geometric pullback of a bounded constructible
complex on the original scheme. The cochain complex is supplied together
with a derived isomorphism to the integral compactly supported direct
image evaluated by the integral point functor.

The proof uses the Weil point-fibre dimension comparison and the
geometric-fibre base change isomorphism for the condensed lower shriek.
The rationalization comparison for the compactification moves the
scalar extension to the point. The point functor then identifies the
rationalization with termwise scalar extension of the cochain complex.
Applying the cohomology functor gives the specified `Module.finrank`
over the universe lift of `PadicAlgCl ℓ`.
