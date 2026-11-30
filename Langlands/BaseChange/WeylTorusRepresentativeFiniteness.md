# Finitely many rational maximal tori up to conjugacy

Let \(F\) be a characteristic-zero nonarchimedean local field and \(S\) a set
containing exactly one representative of each \(\mathrm{GL}_n(F)\)-conjugacy
class of maximal tori in `WeylTorus F n`.
`WeylTorus.finite_of_isRepresentativeSet` proves that \(S\) is finite.

A regular semisimple generator \(\gamma\) of the given centralizer has a
separable characteristic polynomial. `regularMatrixCentralizerAlgebra`
identifies its matrix commutant with the evaluation image of the étale
algebra \(F[X]/(\operatorname{charpoly}\gamma)\), of dimension \(n\). The
invertible elements in that image are exactly the rational points of the
centralizer. `regularCentralizerAlgebraConjugacy` implements any isomorphism
of two such algebras by an invertible conjugating matrix on their evaluation
images. Restricting to invertible matrices gives
`WeylTorus.isConjugate_of_charpolyAlgebraEquiv`.

`finiteSubextensionsBoundedDegree` and `boundedEtaleAlgebraRepresentatives`
give a finite family of models for the algebras of dimension at most \(n\).
Choose a generator and a model index for each representative in \(S\). Equal
indices give an isomorphism of the two algebras through the common model.
The restriction of conjugation to rational points then gives equality of the
two representatives by uniqueness. The choice of model index thus gives an
injection of \(S\) into a finite type.

This finiteness argument combines the regular matrix description of the tori
in Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
caractéristique non nulle* (2011), II.2.10, printed pp. 70–71 (PDF pp. 78–79),
with bounded-degree finiteness of
extensions in characteristic zero. It includes rank zero, where the
characteristic-polynomial algebra has dimension zero.
