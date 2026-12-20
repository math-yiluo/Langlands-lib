# Rational descent to the common Lie grade

`Facet.DescentStatement` concerns one chart `C` realizing common transport
`t`. It asserts existence of tame coordinates on the rational Lie algebra
and, for **any** such coordinates `f`, any rational position satisfying the
root equations and any rational depth, finiteness of the common grade and
$$
  \operatorname{im}(\texttt{f.leading}\;v\;d)=\texttt{t.grade}\;v\;d.
$$
Applied separately to two realizations, this equality is the input of
`Chart.Coordinates.quotient` for each field. It identifies both quotients
with one additive subgroup in the common residue coordinates.

The module states the four assertions that enter the result.

* `CoordinatesStatement` asks for the coordinates of rational vectors in
  the framed tame field. The defining equality uses the actual geometric
  expansion after including the coefficients into the separable closure.
* `FixedGradeStatement` asks for the inclusion from left to right. The
  descent equations use the coefficient at the source depth and the
  initial coefficient of the normalizer multiplier.
* `LiftGradeStatement` asks for the opposite inclusion. A lift must be a
  vector in the rational lattice itself.
* `FiniteGradeStatement` asks for finiteness of the simultaneous fixed
  subgroup even for a table of maps without a realization. The equations
  for a lift of residue Frobenius alone give a semilinear fixed-vector
  problem in finite dimension over the algebraic closure.

`descent_of_pieces` proves the implication from these assertions by taking
the coordinates and the finiteness conclusion directly and applying
antisymmetry to the two inclusions. The module does not prove the four
assertions.

## Origin

This is a formulation in the coordinates of `FacetChart` and
`FacetReduction` of the Lie quotient comparison in Waldspurger,
`waldspurger-endoscopie-changement-caracteristique-preprint`, §2.3,
Lemma 2.3.2. It uses the normalizer action of
`waldspurger-2009-changement-integrales-ponderees`, §§1.2–1.5. Passing
from the pinned apartment to a conjugate changes the scalars on root
lines. Recording their valuations and leading units makes the target
independent of the field. The formulation uses all rational cuts. The
zero-coordinate requirements in `Transport.grade` account for cuts
outside the tame value group.
