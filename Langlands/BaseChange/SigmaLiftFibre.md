# Fibres of σ-lifting for essentially square-integrable representations

`Langlands.BaseChange.sigmaLiftFibre` proves
`SigmaLiftFibreStatement.{u, v, uV, uV', uW}`. For a cyclic extension
of characteristic-zero nonarchimedean local fields \(E/F\), two irreducible
admissible essentially square-integrable representations \(\pi\) and \(\pi'\)
of \(\mathrm{GL}_n(F)\) with a common σ-lift satisfy
\(\pi' \simeq (\kappa \circ \det) \otimes \pi\) for a character \(\kappa\)
of \(F^\times\) trivial on \(N_{E/F}(E^\times)\). This is the essentially
square-integrable case of Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle* (2011), II.4.8, Lemma (2),
printed pp. 90–91.

The proof applies `sigmaLiftFibre_of_ellipticTraceSeparation` to
`ellipticDiscreteTraceSeparation.{u, u, max uV uV', uV'}`. The separation
theorem follows from elliptic character orthogonality. The field and the
finite index type have universe `u`. The family carriers have universe
`max uV uV'` and the reference carrier has universe `uV'`.

In positive rank, the reduction compares the two σ-lift identities using
Schur's lemma and regular transfer. This gives proportional traces on
regular elliptic tests with determinants in the norm subgroup. Averaging over
the characters of \(F^\times/N_{E/F}(E^\times)\) turns this relation into
a finite trace identity on all regular elliptic tests. Separation then
identifies an equivalent determinant twist of \(\pi\). In rank zero, the
reduction gives the equivalence with the trivial character.
