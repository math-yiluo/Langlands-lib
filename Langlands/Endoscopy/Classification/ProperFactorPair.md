# Identifying the two twisted factor keys

The ordered choices in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 include a twist on each side. This module gives a criterion for a pair removal to yield a presentation as in §1.10 on an actual twisted factor. Both the upper and lower factors are specified in advance.

`FactorCatalog` assumes semisimplicity on the Arthur source, the trace presentations of all keys, involutivity of conjugate duality, self-duality for blocks of good type and compatibility of good type within a family at equal degree parity. `of_tensor` supplies the latter three properties from `TensorCatalog` and `PacketCoordinates`. The semisimplicity and trace presentation hypotheses are separate.

## Key and presentation

* For keys in the same family, equal multisets imply equal degrees and hence equal group indices. The presentations then give equal characters on the full Arthur source. Semisimple character rigidity as in `SwapAlignment` identifies the classes and therefore the keys.
* Every parameter multiset is conjugate self-dual. Duality exchanges the two halves outside the good family and fixes every good occurrence. If the larger multiset is the smaller one plus two copies of $b$, cancel the common multiset after dualizing. This forces $b^\vee=b$ with conjugation understood.
* `insert_pair` uses this fact to construct a one-block presentation with the prescribed smaller key. The balance follows from the degree formula. The two degrees have the same parity, so the good types agree. For each block, count the retained good occurrences and the two additional places if the block is $b$ and is good. Their total is exactly the size of the corresponding upper fibre. Equivalences on these fibres give the required placement, including when $b$ already occurs below.

## Use on the ordered factors

`Side.Aligned` requires that the chosen factor groups are in the same family and that the two twisting characters coincide. `Aligned.unchanged` identifies the keys for identical untwisted multisets. For a single GL block, `Aligned.growing` maps both new copies through the actual upper twist and applies `insert_pair`. Self-duality follows from the two parameter multisets, without a separate commutation assumption on the twist. Twist invariance of dimension transfers the boundary condition. At a lower split even group of degree zero the block must have dimension different from one. The result makes no assertion of a proper Levi presentation in the excluded case.
