# Transposition on an induction–Jacquet term

Let $T=i_P r_P$ use normalized induction and Jacquet restriction for a semidirect decomposition $P=MU$ with unimodular modulus on $U$. Assume $P\backslash G$ compact and an induction duality isomorphism given by integration over $K$ (`IsNaturalIntegralDuality`). For smooth complex representations $A,B$, `OrbitTranspose.equiv` identifies

$$\operatorname{Hom}_G(TA,B^\vee)\simeq\operatorname{Hom}_G(TB,A^\vee).$$

If $f$ corresponds to $g$, the value of $f$ on the orbit section of $x$ cut down to a clopen region $C$, paired with $y$, equals the value of $g$ on the orbit section of $y$ over $C$, paired with $x$. This property characterizes the correspondence because these sections generate.

To construct $g$, interchange the variables in the form for $f$, apply induction duality and first adjointness, and obtain a pairing of $r_P B$ with $r_P A$. The coefficient construction is surjective by inverting the two isomorphisms and interchanging variables back. Choose $g$ with the reversed coefficient. Evaluation on orbit sections integrates the coefficient on the Jacquet classes of $ky,kx$ over the part of $K$ above $C$. Reversal therefore gives the same integral. Uniqueness on sections makes the operation involutive with the two objects interchanged. The argument uses the canonical bidual map and requires no reflexivity assumption on $A,B$.

This is a derived construction for the terms of the Aubert complex of AGIKMS, Appendix B, §§B.1–2, pp. 157–159, motivated by the induction comparison of Theorem B.2.3(5).
