# The logarithmic discriminant majorant for regular Cartans

Let \(A\) be a finite-dimensional semisimple algebra over a nonarchimedean
local field \(F\) of characteristic zero, and put \(\Delta(Y)=|\eta(Y)|_F\)
with the additive Haar normalization. For any compact set in \(A\) and any
regular Cartan saturation, `integrableOn_cartanLogMajorant_of_normalizedBound`
gives integrability on their intersection of
\((1+|\log \Delta(Y)|)^m/\sqrt{\Delta(Y)}\) for every natural number \(m\).
The premise is the bound for discriminant-normalized orbital integrals of
Schwartz–Bruhat tests.

The proof bounds the contributing Cartan parameters in a compact set. The
Haar absolute value is a positive power of a compatible norm, so the negative
power estimate for the distinguished adjoint coefficient applies after
rescaling its exponent. The characteristic function of a compact open
superset bounds the orbital integral of the compact cutoff. On regular
parameters the stabilizer quotient embeds as a closed orbit, so the
characteristic function integrates to the finite measure of its preimage.
The single-Cartan Weyl identity then cancels the two inverse discriminant
square roots, and the negative power estimate absorbs the log weight.

`locallyIntegrable_cartanLogMajorant_of_normalizedBound` extends the estimate
to the algebra. It takes finitely many representatives of the conjugacy
classes of regular Cartans. The trace form gives a two-sided Haar measure
on the ambient unit group, while commutativity gives two-sided Haar
measures on the stabilizers. These supply compatible quotient measures for
the single-Cartan estimate. Conjugating each regular element into its
representative gives a finite cover of the conull regular set. Integrability
over the intersections with this cover proves the assertion on every
compact set.

This is the Lie algebra integration argument underlying the dominated
convergence step in Harish-Chandra, *Admissible invariant distributions on
reductive p-adic groups*, notes by DeBacker and Sally (1999), §1.3, Lemma 1.8
and §1.6. The corresponding group argument appears in his 1970 *Harmonic
analysis on reductive p-adic groups*, Part VIII, §3, printed pp. 101–103.
