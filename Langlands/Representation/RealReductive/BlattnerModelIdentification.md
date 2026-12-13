# Identifying a globalization on a compact Cartan

`IsBlattnerModel.exists_ofParameter` identifies the parameter of the
discrete series obtained in `BlattnerModelGlobalization`. Connectedness
gives inner type, and the compact Cartan gives `⁰G = G`. Thus unitarity on
`⁰G` is unitarity on the group. Irreducibility and unitarity give
admissibility, hence a central character. Every split component element is
the identity, so the trivial split character suffices. The assumed
regular character theorem supplies a function on `⁰G`. Transporting the
Blattner spectrum to the canonical Harish-Chandra action lets the assumed
Cartan trace theorem identify its formula at the given parameter.

For this use of regular characters and compact trace compare Wallach,
*Real Reductive Groups I* (1988), printed pp. 290–292, 295, 311 and
323–325, and Knapp, *Representation Theory of Semisimple Groups* (1986),
Lemma 12.8 and its context, printed pp. 436–438.

`isEquivalent_of_cartan_eq` uses the nonvanishing criterion of
`DiscreteEllipticOrthogonalityStatement`, motivated by Wallach I,
§§1.3.3, 8.6.4 and 8.7.3–4, printed pp. 23–24 and 322–325. Equip the
compact Cartan with probability Haar measure. Density of the
Harish-Chandra space supplies a nonzero compact-finite vector in the first
representation. Apply the criterion to this representation and itself.
Reflexivity gives a nonzero moment. The integration set is the preimage
of the open regular set, so `cartanMoment_congr` can replace the character
in the integral by any other character agreeing there. Applying the
criterion to the two representations now gives equivalence.

Finally, `isEquivalent_of_weylConjugate_ofParameter` reduces both split
characters to the trivial one and uses the implication from Weyl conjugacy
to equality in `CompactCartanFormulaOrbitStatement`. The preceding moment
argument then identifies the two representations.
