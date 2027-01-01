# The twisted character of the induction with opposite half twists

`mixedHatTrace` proves `MixedHatTraceStatement`, the identity on
\(\widehat I_{\psi_0}\) in the proof of Proposition 4.5.2 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin (arXiv 2410.13504v3, printed p. 96).

The proof applies `mixedHatTraceReduction`. The theorem `arthurRow` supplies
the source row for \(X\), using common parity and positivity of the total
rank. The first component of `mixedSigned` supplies the single-block
extension for the two copies of the swapped base representation, twisted
in order by \(|\det|^{-1/2}\) and \(|\det|^{1/2}\).

Write \(\varepsilon = \texttt{MixedCross.sign}\; \texttt{lift}\; X\).
To determine the quotient action, `mixedIrreducibleTrace_of_reversal`
combines the Whittaker-normalized reversal `cuspidalReversal` on the paired
cuspidal induction with `rectangleQuotients` for the two transposed
rectangular multisegments. This gives coefficient
\(\varepsilon\) in the alternating twisted trace of the source complex.
The theorem `mixedIrreducibleSignTraceReduction` recovers the terminal
comparison by truncating the trace at the last supporting degree and
using uniqueness of the signed operator on the irreducible quotient.
In terminal degree \(m\), the action there has
coefficient \((-1)^m\varepsilon\) relative to the Arthur action of the
swapped row. The degree sign cancels in the alternating trace.

With this comparison the signed extension on the ordered induction
\(\widehat I_{\psi_0}\) has an operator \(T\) inducing
\(\varepsilon S\) on the subrepresentation and \(\varepsilon A\) on the
quotient, where \(S\) and \(A\) are the given Arthur actions. The reduction
takes \(M=\varepsilon T\). This operator still intertwines the pinned twist.
For each Haar measure \(\mu\), additivity of the twisted distribution along
the exact sequence and linearity in the operator give
\[
 \Theta_{\widehat I_{\psi_0},M}^{\mu}
 =\varepsilon^2\bigl(\Theta_{\pi_{\psi_0^A},S}^{\mu}
                    +\Theta_{\pi_{\widehat\psi_0},A}^{\mu}\bigr).
\]
The prefactor is one because \(\varepsilon\) is a power of \(-1\).
The auxiliary self-dual measure used to construct the signed extension
places no restriction on \(\mu\).
