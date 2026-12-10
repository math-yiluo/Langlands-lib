# Positive systems and compact Cartan characters under translation

The change from \(\lambda+\mu\) to \(\lambda\) appears in Knapp, *Representation Theory of Semisimple Groups* (1986), Proposition 10.44 (b), equation (10.77), printed pp. 379–381. In §XII.7 the parameter is chosen on printed p. 460, and the compact-Cartan alternating sum appears in the proof of Theorem 12.26 (b′) on printed p. 466. Theorem 12.7 (a) on printed p. 436 gives the discrete-series numerator used before the shift.

`positiveRootsOfForm_add_eq_of_dominant` applies when \(\lambda\) and \(\mu\) are dominant for \(\Delta\) and their sum is regular. The root pairing is additive in the parameter, so a root in \(\Delta\) pairs strictly positively with \(\lambda+\mu\). This gives an inclusion between positive systems. On the compact Cartan each root is purely imaginary and its negative is also a root. Each of the two systems therefore contains exactly one root from each pair \(\{\alpha,-\alpha\}\), which makes the inclusion an equality.

`compactWeylConjugation` descends conjugation of the compact Cartan subgroup \(B\) from its normalizer in the identity component to the quotient by the kernel of that action. The action of each Weyl element on \(B\) is continuous because, for a representative \(n\), it is \(b\mapsto nbn^{-1}\). The inverse Weyl element acts on an exponential \(\exp X\) by \(\exp(\operatorname{Ad}(n^{-1})X)\). Thus pulling a character \(\eta\) of differential \(\mu\) back by inverse Weyl conjugation gives a character of differential \(w\mu\).

`translate_compactCartanNumeratorCharacter` divides the continuous character of differential \(w(\lambda+\mu)-\rho_\Delta\) by this pullback of \(\eta\). The resulting character on \(B\) has differential \(w\lambda-\rho_\Delta\).
