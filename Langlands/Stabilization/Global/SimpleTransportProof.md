# Comparing the relative maps through their block actions

`simpleTransport` proves `SimpleTransportStatement`. The range theorems
`Unitary.rangeStatement`, `BC.rangeStatement` and `Even.rangeStatement`
give existence and uniqueness in both directions through the common block
map. In type D the latter theorem uses the block map together with the
residual bit, and gives the component test in the chosen charts. Uniqueness
on the linear side makes the parity formula valid for any presentation of
the given twisted map.

For composition in types B and C, the signed permutation in the common
block presentation must be the one paired with the absolute map by
`Unitary.Paired`. Two paired maps compose. The first flip determines
whether the next permutation reads the ordinary index or its reversal.
Commutation with reversal makes the resulting flip the exclusive or of
the two flips. Composing relative maps gives a relative map, so the
block description can be recovered from the composite.

In type D write the transport in block coordinates by applying the turns
on the two flags. Under composition the two turns on the intermediate
flag cancel. `Even.Chart.corresponds_iff` writes each such map as a
signed map of type C preceded by the reflection of the last axis to the
power $z$. When the second reflection is nontrivial, a residual axis
remains at the middle flag and hence also at the first flag, since the
last cuts agree. The first type C map fixes the last axis and the
reflection commutes with it. The two reflections therefore combine by
addition modulo two. The resulting bit is still admissible, and the type
C composition calculation gives the required common block map.
