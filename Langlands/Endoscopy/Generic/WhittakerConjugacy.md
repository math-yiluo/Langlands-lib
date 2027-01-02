# Changing the representative of a Whittaker datum

AGIKMS, Conjecture D.1.1, p. 180, fixes a Whittaker datum. To compare
the genericity tests in Appendix D.3 with tests on a separate list of
representatives, it suffices to know how the underlying spaces of
functionals change under rational conjugacy.

Let \(w,w'\) be representatives as in [`Datum`](Datum.md) on a group
\(G\) of rational points. Write \((U,\chi)\) and \((U',\chi')\) for
their unipotent subgroups with character. `WhittakerDatum.Conjugate`
requires an element \(g\in G\) and an isomorphism \(e:U\to U'\)
such that \(e(n)g=gn\) and \(\chi'(e(n))=\chi(n)\) for every \(n\).
Only the subgroups and characters in \(G\) enter this relation.

`WhittakerConjugacyStatement` asserts that under this condition every
complex representation \(\pi\) of \(G\) admits a linear equivalence
\[
  \operatorname{Hom}_{U'}(\pi,\chi')\simeq
  \operatorname{Hom}_{U}(\pi,\chi).
\]
The spaces consist of algebraic functionals. The component pairing is
separate from this assertion.
