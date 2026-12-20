# Transfer through a diagram of local Lie families

`StandardDiagram.LocalData` gives the ordinary and induced terms of
`StandardDiagram.Realization` by local Lie families. This implements the
reduction of Waldspurger, *Changement de caractéristique et intégrales
orbitales pondérées*, §7.3 and §§8.1–8.7, pp. 1812–1817, with the Lie
unit test and discriminant convention of Halleck-Dubé, §16, pp. 149–150.
The two fields share a diagram, real coordinate frames and a function
on cocharacters. The ordinary character on each fibre must evaluate
that function in every ordinary chart above the **original** parameter.
This allows the projected ordinary parameters to have a larger Weyl
group without losing the dependence of the character on the lift.

`Good` requires `LocalLieFamily.ComparisonData` for the ordinary family
and at every induced node. In particular the measures are standard.
The following results are conditional on the ordinary kernel description
in each field and on `WeightedFacetIndependenceStatement`. They also
require `WaldspurgerGood` at a bound for the rank of the character lattice.

* `compare` applies `compared_projected` with the common cocharacter
  function, and `compared_one` at every induced node. The lattice
  equivalence of each restriction preserves rank, so one bound suffices.
* `labellings` supplies the regular labelling theorem for the initial,
  projected and induced parameters. `all_of_integral` uses these
  labellings in `OrdinaryComparison.all_of_integral`, which propagates
  the comparisons through stable subtraction. The toral integrality
  statement in the target field gives support for every family there.
  This extends the equation to all regular parameters. With support in
  both fields, `all_iff` gives equivalence over all regular parameters.
* `of_laurent` uses `ComparisonFields.laurent` in reverse order. Given
  local data over the Laurent series field of the target residue field,
  its integral identity suffices for the target identity. The quotient
  group and the action on every root datum remain fixed.

These results assume local models on both sides. Existence of a model
with the required character and normalization is a separate question.
