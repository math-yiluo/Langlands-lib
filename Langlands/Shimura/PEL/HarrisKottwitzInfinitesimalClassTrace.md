# Regrouping Harris traces by infinitesimal class

Fix a Hilbert spectrum, a real central character \(\chi\), a compact open
finite level \(K\), and a finite adelic representation \(\pi\).
Among the supplied columns at level \(K\), the ambient index set
requires the coefficient's dual infinitesimal character and equivalence
of the scale-twisted finite factor to \(\pi\). Given a `Fintype` on that
set, `infinitesimalClassIndices` selects the columns whose compact-finite
modules are isomorphic to that of `P` for both the compact action and the
complex Lie algebra action.

The cardinality and trace identities assume a division algebra, a
compact canonical quotient, the Harris rank alternative, continuity of
\(\chi\) on the full real centre, and an irreducible admissible \(\pi\)
with nonzero \(K\)-fixed vectors. When `P` has full central character
\(\chi^{-1}\) and the dual infinitesimal character,
`automorphicMultiplicity_eq_card_infinitesimalClassIndices` identifies
this cardinality with the Harris multiplicity. Transport of the dual
infinitesimal character supplies the membership criterion for
`automorphicMultiplicity_eq_card_of_levelColumns`. The rank alternative
and full central characters give irreducibility of the real
Harish-Chandra modules used in that count.

For a list that separates infinitesimal classes and covers the classes of
nonzero multiplicity and dual infinitesimal character, each column has a
unique class in the list. Each representative is unitary on the norm-one
group and has full central character \(\chi^{-1}\). The trace values
are supplied through `HasTrace` at the same measure and function for
every dual-level column and every representative. A column's own
multiplicity is nonzero because its class contains the column itself.
In each class, the equivalence of the unitary real realizations gives
equality of traces. Summing by these fibers gives one trace per
representative weighted by its multiplicity. The vanishing hypothesis
gives trace zero on representations with full central character
\(\chi^{-1}\) outside the dual infinitesimal character.
