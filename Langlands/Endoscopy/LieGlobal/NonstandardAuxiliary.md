# Simultaneous nonstandard units at auxiliary places

`NonstandardAuxiliaryUnitStatement` derives an almost-everywhere hypothesis
for nonstandard triples from the uniform local `NonstandardUnitStatement`.
The local comparison is that of Waldspurger, *L’endoscopie tordue n’est pas
si tordue, intégrales orbitales* (15 May 2006), §4.10, p. 52, with the
scales of §1.7 (1) and the matching of measures of §3.10. The quantifier
over places is modeled on the condition (lf) in Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §1.4, p. 156, and §10.4, p. 216.
Those passages concern ordinary endoscopy. The implication here is a
derived arithmetic step for the nonstandard case.

Choose a number field, a distinguished finite place, any finite set of bad
places, a common rank bound, a lower bound on auxiliary residue
characteristics, and a finite list of nonzero rational scales. A single
finite exceptional set contains the distinguished and bad places. Outside
it, the residue characteristic exceeds the supplied lower bound, and every
listed rational and its reciprocal is a unit both in the completed integers
and in the sense of `RatPrimeUnit`. By the two scaling identities in
`LeviTriple`, the same list applies to roots and coroots. Including
reciprocals permits a triple with the inverse scales as well.

`NonstandardUnitsAt` requires the local identity at the actual completion
simultaneously for all triples of the indicated ranks and scales, all
reductive integral models, both ambient Haar measures normalized on their
integral points, and tests equal to the hyperspecial Lie lattice indicators.
`LeviTriple.Matches` includes the centralizer measures and convergence and
quantifies over regular parameters. The exceptional set is chosen before
these data. The statement imposes no hypotheses on models or residue
characteristic at the distinguished place. Constructing global triples,
producing integral models away from finitely many places, and proving the
local unit theorem are separate problems.
