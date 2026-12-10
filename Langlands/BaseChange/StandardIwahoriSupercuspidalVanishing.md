# Supercuspidal vanishing on standard Iwahori fixed vectors

`StandardIwahoriSupercuspidalVanishingStatement` asserts that a supercuspidal
complex representation of \(\mathrm{GL}_{m+2}(F)\) has zero fixed space under
the standard Iwahori of a nonarchimedean local field \(F\).

The proof takes the contracting element \(s\zeta\) for the parabolic of shape
\((m+1,1)\). The ambient rotation \(\zeta\) normalizes the Iwahori, so its
action on the fixed space is injective. Averaging after \(s\zeta\) is the
composition of this action with the simple compression for \(s\), which is
injective by `standardIwahoriSimpleCompression`. Every power of the resulting
compression has zero kernel.

The kernel of the quotient map on the fixed space is the supremum of the
kernels of these powers by `Jacquet.powerKernelSup_eq_ker_of_iwahoriContraction`.
Supercuspidality makes the Jacquet quotient for this proper parabolic zero.
Injectivity of the quotient map therefore forces the Iwahori fixed space to
be zero.
