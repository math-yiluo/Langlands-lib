# The normalized single-field height formula

`heckeFormula` proves `HeckeFormulaStatement`. For every allowed choice
of indices, the coefficient at \(H\) of `Transport.formula` equals the
Haar probability that \(mk\) has Iwasawa height \(H\) when \(k\) is
distributed uniformly on the grade kernel.
The formula is the single-field calculation in Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées* (2009), Proposition 4.5, pp. 1780–1782.

The identities in `heckeOrbit` describe the
grade-kernel orbit in terms of lifts of \(n_5\), \(n_2^{-1}n'n_1\)
and \(n_1^{-1}\), and an additive height shift from \(l_4\).
The proof applies `heckeFormulaReduction` to `heckeOrbit`, `iwahoriIndex`
and `bernsteinRealization`. The reduction expresses the probability as
three successive double-coset averages. The index theorem supplies their
normalizing factors, and the Bernstein realization identifies the averages
with the action of the three Hecke operators on the spherical sum.
Multiplication on the left by the height monomial for \(l_4\) restores
the shift before taking the coefficient at \(H\).
