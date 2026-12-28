# Ordinary class weights of a pointed datum

Let `d` be a pointed endoscopic datum over a finite group acting on the
ambient based datum. Fix a local field, an unramified quotient onto that
group, and a local Lie family for the ambient action at the full Levi
subset. For each regular parameter of `d.parameterAction` and `d.rootSet`,
`PointedDatum.existsUnique_weights` proves there is exactly one function
on the ambient rational classes over `d.ambientImage` evaluating to
`d.unitCharacter` in every ordinary chart above the endoscopic orbit.
The character convention is inverse evaluation of the dual point on
cocharacters. There is no center index or ellipticity hypothesis.

## Descent and change of chart

The argument adapts the chart computations of `Weighted.InducedCharacterProof`
to the action of `Ngo.PointedDatum`. It uses the coordinate comparison,
chart transition, pairing and invariant transport lemmas of that module.

* `lift_rootSet_weyl` uses `rootSet_weyl` and `kappaWeyl_fixed` to lift
  every element of the endoscopic reflection group to an ambient
  automorphism fixing the dual point.
* For a regular toral representative, `chart_action` computes the Galois
  action on the torus character lattice. Parameter invariance supplies an
  endoscopic Weyl correction to the pointed action. The chart supplies an
  ambient Weyl correction to the original action. The two corrected
  actions differ by an ambient Weyl element by `weight_twist`, and agree
  on the regular vector. Freeness identifies them. The pointed action
  fixes the dual point, as does the endoscopic correction. The perfect
  pairing of the two lattices then gives `chart_fixed`, a fixed dual
  element on the rational centralizer torus.
* Two charts over the same endoscopic orbit identify the same centralizer.
  Freeness identifies the ambient chart transition with the endoscopic
  Weyl element relating the representatives. Thus the pulled-back dual
  point is unchanged under the induced cocharacter map. Functoriality of
  torus duality and of the rational class invariant gives `chart_evaluates`
  with inverse character in the second chart.
* A regular representative and a nonempty chart give existence.
  `OrdinaryChart.Evaluates.unique` in that chart gives uniqueness.

`unweightedData` uses these weights, the ambient projection and the
endoscopic parameter restriction to assemble `StandardDiagram.LocalData`
from the two specified local Lie families. `unweightedData_good` passes
through the comparison data of both families. The construction does not
identify the resulting character with an independently specified transfer
factor or construct the local families themselves.
