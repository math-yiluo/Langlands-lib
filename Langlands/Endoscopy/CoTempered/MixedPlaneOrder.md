# One inducing order at the split plane

`MixedPlane.SelectedOrder` is the negative segment order and Jacquet product
for one selection in the smaller presentation, using the ordinary label of
`MixedScalar.Coordinates` and a Weil family of the original inducing labels.
This is a derived simplification of the inducing step in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§7.6, proof of Lemma 7.6.1, p. 134, in the case of the split plane over the
empty base.

* `uniqueSelection` compares any two selections. The base occurrence is
  unique when it exists. Its standard quotient determines the swapped
  label, and the assigned duality determines the original label. The two
  fibers have cardinality one by the selected multiplicities. Equality of
  the three occurrences therefore gives equality of the selections.
* `catalog_of_coordinates` changes Weil models in the catalog identity.
  Every relevant label occurs among the original inducing blocks. Expanding
  the traces of both tensor products reduces the comparison to equality
  with the trace of that block on the Weil group.
* `SelectedOrder.source` takes the label and infinitesimal data from the
  ordinary coordinates and transports the given order and product along
  uniqueness. It uses the range and trace catalog, the realization of the
  original smaller induction, the standard module existence inputs and
  vanishing of the Jacquet operation at missing blocks.
  `SelectedOrder.ofTransfer` gets this vanishing from the absent-block
  transfer at the swapped occurrence by `JacquetOccurrence.outsideOfTransfer`.

The selection, order and product in `SelectedOrder` are hypotheses. The
uniqueness argument does not assert uniqueness of the orders themselves.
