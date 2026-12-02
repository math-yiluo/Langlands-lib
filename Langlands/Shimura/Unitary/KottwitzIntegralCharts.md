# Integral charts over a rational place

`exists_integralUnramifiedChart` assembles an integral chart at a rational
place where the CM field is unramified. It takes split charts that
identify the completed basis lattices with integral matrices, integral
coordinates for the action of the involution on the basis, and
integrality of \(2^{-1}\) at every place above the rational place.

At a conjugation-fixed place, `exists_fixedPlace_integralChart` supplies
the antidiagonal form. In each two-place orbit, the proof orders the
places and keeps the given chart at the smaller one. At the larger one,
it composes the inverse tensor conjugation, the chart at the smaller
place, and transpose with conjugation of coefficients and reversal of
both indices. The tensor map and the transpose each reverse
multiplication. Together with the action on scalar matrices, this
gives an algebra isomorphism over the completed field. Completed
conjugation preserves integrality in both directions. The tensor
conjugation lattice comparison then shows that the new chart still
identifies the completed basis lattice with the integral matrices.

The antidiagonal equation holds at the larger place by construction.
At the smaller place it follows by applying the larger-place equation
to the involuted tuple and using the two-step identities for tensor
and scalar conjugation. Under the rational tensor decomposition these
equations give the involution field of `UnramifiedChart`.

This construction gives the orbitwise chart and integral order
comparison for conditions (a) and (b) of R. E. Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. **108** (1992), pp. 655–656.
