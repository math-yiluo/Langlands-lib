# Infinitesimal equivariance of the Frobenius adjoint

The compact-finite adjoint `frobeniusAdjoint` intertwines the real Lie
algebra operator at the Hermitian-dual parameter with the derived action in
the unitary representation.

`frobeniusAdjointSmooth` takes the same compact-finite input and regards the
output as a vector in the smooth representation with its derivative
topology. It satisfies `IsCompactFamilyIntertwinerAt` at the
Hermitian-dual parameter, with the infinitesimal directions taken along
the lifted exponential.

The proof transports the first input to a smooth section at the dual
parameter and uses the Frobenius section at the original parameter as the
second input. The compact Haar pairing of the two sections is invariant
under simultaneous translation. On the product of a compact interval and
the lifted maximal compact, continuity of the pointwise derivative gives a
uniform bound, which permits differentiation under the integral. The
derivative of the pairing is consequently zero, with one term for each
infinitesimal action.

On the unitary side, differentiation of the Hilbert inner product of two
simultaneously translated vectors gives the same skew-adjoint identity.
The defining Haar pairing identity of the adjoint lets one compare the two
derivatives. Testing against the difference of the two resulting
compact-finite vectors proves the equivariance.

This is the infinitesimal intertwining step for the minimal principal-series
quotient used in Bernstein and Krötz,
[Smooth Fréchet globalizations of Harish-Chandra modules](https://arxiv.org/abs/0812.1684v3),
§11.3.
