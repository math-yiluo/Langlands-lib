# Choosing the reduction measures at once

`pairedLocalMeasures` proves `PairedLocalMeasuresStatement`. First,
`StableLieFamily.measureSystem` works with prescribed regular representatives
for one family. For each parameter choose an ordinary chart at the full node
and the reduction Haar measure in its coordinates. At each other node and for
each class, `localStabilizerChart` supplies a chart whose pullback has the same
regular representative. `ToralChart.existsUnique_iso` identifies the two tori,
giving the required continuous identifications of stabilizers. Use
`torusLieMeasure` to induce the measures in the ordinary sum.

Each node restriction is injective. The dependent choice lemma `extendChoice`
therefore extends these assignments to the node's entire parameter space,
using the original measures off the image. The full-node chart persists under
this replacement since its fields only involve geometric data. The conditions
defining unramifiedness are unchanged as well.

Finally, choose the first representatives from regularity and use the inverse
of the given equivalence to prescribe the transported representatives on the
second side. Correspondence of root hyperplanes proves their regularity.
`toralCentralizers` gives compatible tori in the resulting charts and
`pairedReductionHaar` pairs their reduction measures. This construction uses
one pair of measure systems over the entire graph.
