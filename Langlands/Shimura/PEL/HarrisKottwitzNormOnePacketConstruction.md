# Packet membership from the Harris norm-one chart

`harrisNormOnePacketRepresentation` constructs a real packet member when
every element of the norm-one group has positive multiplier. The unitary
chart data include a continuous irreducible admissible Hilbert action and
compatible finite-vector differentiation. The coefficient module is
finite-dimensional and its action after extension to \(\mathbb C\) is
irreducible. The chart action is unitary and all pairs of its Hilbert
vectors have square-integrable coefficients for sigma-finite two-sided
Haar measures. Its centre acts by the inverse coefficient character
on the norm-one part of the real centre. Its infinitesimal character on
the norm-one Lie algebra agrees with that of the dual coefficient.

The scalar extension needs the derivative of the positive scalar
character. `hasDerivAt_positiveScalarCharacter` obtains it from continuity
and multiplicativity. For the restriction \(f\) along the positive scalar
exponential, set \(F(t)=\int_0^t f(x)\,dx\). Then \(F'(0)=1\), so there is
some \(b\) with \(F(b)\ne0\). Translation of the integral gives
\(f(t)=(F(t+b)-F(t))/F(b)\), which is differentiable at zero.

Compact and exponential transport give the real representation. Haar
transport gives its square-integrable coefficients and the scalar
extension gives its central character. Conjugation by the finite-vector
equivalence identifies the two enveloping algebra actions after
restriction to the norm-one Lie algebra. The central character fixes
the split Lie direction, so the common infinitesimal character on the
norm-one Lie algebra yields the full dual infinitesimal character.
