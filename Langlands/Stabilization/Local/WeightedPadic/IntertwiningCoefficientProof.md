# Recovering Laurent coefficients from compact height fibers

`intertwiningCoefficient` proves [the coefficient identity](IntertwiningCoefficient.md)
for a continued standard intertwining fraction \(A\). The proof uses the
compact picture and the Fourier argument of
[IntertwiningFourier](IntertwiningFourier.md).

## A common family of convergent integrals

Enlarge the common compact subgroup to a compact open subgroup. Both
charts are flat at the given level because the level lies in that
subgroup. Use the common convergence region and the restriction to a
fixed block from [StandardIntertwiningProof](StandardIntertwiningProof.md).
These give finite expansions \(B,d\) on the complex twist group and an
open set \(U\) containing all unitary translates of some twist \(a\).
On \(U\), the standard integral \(T_z\) exists, \(d(z)\ne0\), and
\(B(z)=d(z)T_z\).

On the open subset where the denominator \(D\) of \(A\) is nonzero,
uniqueness identifies the two operators. This subset is nonempty by
density. With \(P\) the numerator, the equality \(dP=DB\) there extends
to all twists by uniqueness of finite expansions. Cancelling \(d\) on
the translates gives \(P(z)=D(z)T_z\), even at zeros of \(D\).

## Coefficients and arbitrary tests

Fix an input vector, a compact argument and a smooth dual vector.
Split the absolutely convergent scalar integral at each translate
according to height. Multiplication by \(D\) convolves these fiber
integrals with its finitely many coefficients. Subtract the tested
numerator and apply `StandardChart.series_zero` to the resulting
summable Fourier series. This proves the identity for every smooth test.

The section on the radical quotient is locally constant by descent.
Each height fiber is clopen and [compact](IntertwiningHeightFiberProof.md).
Restricting the section by its indicator therefore gives a finite-valued
simple function with finite-measure support. Its algebraic integral is
a vector whose evaluation by any linear form is the scalar fiber
integral. The smooth bidual injection turns the identities on smooth
tests into a vector equality. Applying the requested algebraic linear
form gives the result.
