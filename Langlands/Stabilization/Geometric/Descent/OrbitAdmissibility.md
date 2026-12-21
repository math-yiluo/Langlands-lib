# Testing admissibility on a rational orbital distribution

Arthur, *A stable trace formula I*, §1, pp. 15–19, tests admissibility on the
semisimple support. For a `RationalOrbit` with semisimple representative $s$,
`polynomial` is the characteristic polynomial of $\operatorname{Ad}(s)-1$
over the number field. For any `DistributionBasis` the image of the
semisimple class under `weylTuple` is exactly the singleton consisting of
the localizations of this polynomial.

Indeed, a scheme-central section commutes with each point of the Lie kernel
on the dual numbers, so its adjoint action is the identity. Multiplication
by such a section and conjugation both preserve the polynomial. This gives
constancy on the whole orbit, which contains its representative. Applying
`weylPolynomial_localize` and composing the field maps identifies the value
there. `RationalOrbit.semisimple_orbital` supplies the required equality of
classes for the basis.

Consequently `admissibleΓ_iff_unit` reduces admissibility of the orbital
index to the following implication. If the global polynomial is integral
outside $S$, its lowest nonzero coefficient must be a unit outside $S$.
This follows from the singleton criterion since the polynomial is monic and
`RationalOrbit` already includes the archimedean places in $S$.
