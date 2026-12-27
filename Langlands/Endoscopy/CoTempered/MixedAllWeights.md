# Infinitesimal classes of the mixed comparison in common coordinates

`AllWeightsStatement` is an internal compatibility result for the use of
infinitesimal characters in case (c) of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
§7.6. It relates the two concrete constructions in `LocalAubertWeil` to
`MixedAllField.Data`. Its formulation comes from changing the Weil coordinates
of the diagonal parameter. For each block one needs the entire multiset of
irreducible constituents, including multiplicities.

Given field models `M` and infinitesimal data `R` for the same table,
`Comparison M R` asserts `MixedAllField.Realization M` and the existence of a
single equivalence from the class type of `R` to irreducible Weil classes at
the place. This equivalence must intertwine the specified dualities and send
`R.classes b` to the infinitesimal classes of the representative `M.rep b`
for **every** block `b`. In particular it works on the marked GL block.
`Comparison.atPlace` transports the assertion along an equality of places.

The statement has two parts.

* For an ordinary table assume a topological group of ground Weil coordinates,
  a key of the table's kind, an ordinary catalog `O` and no quadratic lift.
  `groundNorm H` pulls back the ground field norm along `H.base`. The
  comparison holds for `(O.blocks (groundNorm H)).data`, with ordinary duality.
  The key supplies a common change of coordinates between the two models.
* For a quadratic table assume a lift `s` equal to the one recorded at the
  place and a Weil catalog `R` for `s` realizing the classes of `M.rep`.
  The comparison holds for `InfinitesimalData.ofQuadratic R`, with conjugate
  duality for `s`. Here both constructions use the same Weil subgroup.

This file states the comparison. It does not supply the catalogs or identify
an arbitrary Aubert family's infinitesimal data with either construction.
