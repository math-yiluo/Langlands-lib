# Common residue coordinates from a given unramified quotient

`ComparisonFields k π L` starts with a finite unramified quotient
\(\pi\) over \(F\). It supplies a quotient onto the same finite group
over \(L\), a common map from \(\operatorname{Gal}(\bar k/k)\), and
both `LabelField` structures. This implements the choice of fields in
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §1.4, p. 1758, for the regular parameters of
§7.1.

`nonempty_iff` proves that such data exist exactly when both residue
cardinalities equal \(|k|\). The forward direction uses the two residue
isomorphisms. For the converse choose base frames using the cardinality
equalities. `tameFrameExistence` and `tameGrading` extend each choice.
The forward implication in `tameQuotient` factors \(\pi\) through the
first residue action. The reverse implication over \(L\) supplies its
unramified quotient. This argument imposes no relation between the
uniformizers on the two sides.

`ofCardEq` takes \(k\) to be the actual residue field of \(F\).
`laurent` takes the second field to be \(k((X))\) with the \(X\)-adic
valuation, using `LocalField.Laurent.residueCardinality_eq`.
`laurent_char` checks that its characteristic is the prime characteristic
of \(k\). Finally `exists_match` applies `regularLabelling` on both sides
under the rank and good prime bounds. Every rational regular parameter
has a match with equivalent integrality.
