# Conjugating the character in an extension constant

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §2.6, pp. 50–52, places the conjugate character in
both the gamma factors and the lambda factor in (S1′). The latter character
is the point of difference from (S2′) in Remark 2.6.1. This module computes
the change for one p-adic extension by the determinant law for local constants.

`oppositeCharacter` sends \(x\) to \(\psi(-x)\), the conjugate of
\(\psi(x)\) by unitarity. It commutes with trace pullback because the trace
is additive. `selfDual_neg` shows directly that a self-dual measure remains
self-dual. The first Fourier transform with the new character is the old
one evaluated at the negative argument. The integrand of the second
transform is then the original integrand composed with negation. Negation
preserves additive Haar measure, giving both integrability and inversion.
`oppositeMeasure` and `oppositeTraceMeasure` retain the supplied measures.

Let \(E\subseteq L\) be finite intermediate fields, let \(w\in W_E\) map
to \(-1\) by the system's reciprocity, and use the trace character upstairs.
For a supplied common-closure local-constant system and the induction law
`Inductive.SystemInductionCorrectionStatement`, `extensionLambda.opposite`
proves
\[
  \lambda(L/E,\overline\psi)
   = \det(\operatorname{Ind}_{L/E}1_L)(w)\,\lambda(L/E,\psi).
\]
Indeed `extensionLambda.eq_ratio` removes the two half twists. The
fixed-measure character scaling theorem in `NonabelianScalingProof`
applies to the two terms of that quotient. `epsilon_neg` uses
\(|-1|=1\) to eliminate the degree factor. The determinant upstairs is
trivial on every lift of \(-1\), leaving just the displayed determinant.
No nontriviality of this determinant for a particular extension is assumed
or asserted.
