# Conjugation of compact germ expansions

Let \(G=\mathrm{GL}_n(F)\), and let \(\kappa\circ\det\) be trivial on the
centralizer of \(\gamma\). Use compatible quotient measures at \(\gamma\)
and \(\gamma'=x^{-1}\gamma x\) for the same ambient Haar measure, with the
centralizer measures related by conjugation by \(x^{-1}\).
`cyclicCompactGermConjugation` carries a compact germ expansion at
\(\gamma\) to one at \(\gamma'\) with every coefficient multiplied by
\(\kappa(\det x)^{-1}\). In particular, the coefficients stay equal
when the determinant character of the coordinate change is one.

The representations, intertwiners and signed rotation pairings are the
same in both expansions. The proof applies
`kappaOrbitalIntegral_conj_of_compatible` to each Iwahori bi-invariant
test and distributes its character factor over the expansion. This is
the change of coordinates for the determinant-weighted compact germ
expansion of Waldspurger III.4, with the conventions of II.2.
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5)
