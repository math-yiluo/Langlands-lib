# Rational descent to the common Lie grade: proof

Module `Langlands.Endoscopy.Weighted.FacetDescentProof`.

`Langlands.Endoscopy.Weighted.Facet.descent` proves
[`DescentStatement`](FacetDescent.md) in the same universes `i x y r u` and
with no hypothesis beyond those of the statement. Let a chart `C` realize a
transport `t`. Then tame coordinates `C.Coordinates` exist. For all
coordinates `f : C.Coordinates`, every rational position `v` with
`t.Position v` and every rational depth `d`, the common grade `t.grade v d`
is finite and
$$
  \operatorname{im}(\texttt{f.leading}\;v\;d)=\texttt{t.grade}\;v\;d .
$$

## Proof

The theorem applies `descent_of_pieces` from
[`FacetDescent`](FacetDescent.md) to the four proved assertions of that
module:

* `coordinatesStatement` ([FacetCoordinatesProof](FacetCoordinatesProof.md))
  proves `CoordinatesStatement`. This gives the first conjunct
  `Nonempty C.Coordinates`.
* `finiteGrade` ([FacetFiniteGradeProof](FacetFiniteGradeProof.md)) proves
  `FiniteGradeStatement`. This gives the finiteness of `t.grade v d`. It
  holds for every transport, whether or not a chart realizes it.
* `fixedGrade` ([FacetFixedGradeProof](FacetFixedGradeProof.md)) proves
  `FixedGradeStatement`, the inclusion
  $\operatorname{im}(\texttt{f.leading}\;v\;d)\le\texttt{t.grade}\;v\;d$.
* `liftGradeStatement` ([FacetLiftGradeProof](FacetLiftGradeProof.md))
  proves `LiftGradeStatement`, the opposite inclusion
  $\texttt{t.grade}\;v\;d\le\operatorname{im}(\texttt{f.leading}\;v\;d)$.

`descent_of_pieces` combines the two inclusions by `le_antisymm` in the
lattice of additive subgroups of the residue coordinates. The module adds
no further argument.

## Origin

[FacetDescent](FacetDescent.md) records the source of the statement:
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3, Lemma 2.3.2, with the normalizer action of
`waldspurger-2009-changement-integrales-ponderees`, §§1.2–1.5. The proof
pages linked above describe how each assertion is proved.
