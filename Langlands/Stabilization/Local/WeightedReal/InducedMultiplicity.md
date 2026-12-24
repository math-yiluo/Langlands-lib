# Uniform multiplicity bound for normalized induction

`InducedMultiplicityStatement` supplies the compact type hypotheses of
`SmoothWeightedTraceStatement` for normalized induction from admissible
unitary data of finite length. It is an intermediate estimate for the
smooth weighted characters in Waldspurger, *La formule des traces locale
tordue*, §§2.7 and 5.4, and Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, V.1.2, pp. 468–470.

Let \(P\) be a parabolic pair for a real reductive group \(G\), with
maximal compact subgroup \(K\) and zero Levi \(M_0\). For an ordinary
Hilbert representation, `IsAdmissibleFinite` records admissibility at the
specified maximal compact and finite length of the Harish-Chandra module.
These are the conditions used in `OmegaRepresentation.AdmissibleFinite`.

Suppose \(\sigma\) on \(M_0\) satisfies these conditions and is unitary.
There is a natural number \(n\) such that each irreducible compact type
\(\tau\) occurs in \(\sigma\) with multiplicity at most \(n\dim\tau\).
Every normalized induction of \(\sigma\) at a complex split exponent
\(\nu\) is admissible and satisfies the same estimate for irreducible
\(K\)-types. Thus \(n\) may depend on \(\sigma\) but is independent of
\(\nu\) and the compact type.

This estimate combines finite orthogonal decomposition, the compact type
bound for irreducible unitary representations and the transfer of the
bound under normalized induction by Frobenius reciprocity. The assertion
concerns only the ordinary action. It requires no unitarity assumption on
the induced representation.
