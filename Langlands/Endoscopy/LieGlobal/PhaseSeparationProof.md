# Factoring both phase integrals

The theorem `phaseSeparation` proves [the separation equation](PhaseSeparation.md)
using [`adelicPhase`](AdelicPhaseProof.md). This is a step towards the
product of constants in Waldspurger (1997), §10.11, p. 229.

For rational \(t\), `PhaseSeparation.split_character` separates
\(\psi(t x B y^t)\) into its two factors. Both coordinate projections
preserve sums and products. On the infinite part, the rational parameter
\(b\) identifies the result with the trace character. Taking \(t=1\)
gives the Fourier kernel. Taking \(t=1/2\) and \(y=x\) gives the half phase.

`PhaseSeparation.split_fourier` applies
[`integral_rect_tensor`](../../Global/RankinSelberg/EqualAnalyticProduct.md)
to the two factors of the Fourier integrand. It yields precisely the
product of the two bicharacter transforms times the positive scalar \(c\).
This calculation does not require symmetry of \(B\).

`PhaseSeparation.split_integrals` places the given pure tensor in the
Schwartz–Bruhat span. For symmetric \(B\), `adelicPhase` equates the two
whole-adele integrals. Applying the tensor integration formula to each
outer integral gives
\[
 c^2 R_A(g) R_D(h)=c I_A(g) I_D(h).
\]
The lemma `rowConstant_ne_zero` permits cancellation of one copy of \(c\).
Neither test integral needs to be nonzero for this argument.
