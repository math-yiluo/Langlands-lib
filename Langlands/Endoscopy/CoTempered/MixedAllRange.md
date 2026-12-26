# Packet bounds and the negative singleton in the mixed case

`MixedAllRange.AllRangeStatement` isolates two uses of induction in the
comparison with the smaller member of AGIKMS §7.6, case (c), pp. 132–136.
It is an internal consequence of the packet hypotheses and the two
presentations in `MixedKeys.Pair`.

Let `P.x` be the smaller mixed key and `P.y` its partner with the two
copies of $\mathrm{SL}_2$ interchanged. Suppose the original key is
co-tempered and belongs to the group `G` or has smaller degree. Assume
`LocalSystem.PacketInput G`, `StandardRange`, `DeligneTwist` and good
type of the distinguished GL block in the original presentation.
Then `Facts P G` asserts the following.

* Both keys have degree strictly below that of `G` and satisfy ECR2.
  For each component representative, both actual twisted factor keys
  have degree strictly below that of `G` and satisfy ECR1. These are
  the two instances of `Below`.
* At the component of `P.p.flipAll`, the minus multiset consists of
  one copy of the original distinguished GL block. Its twisted negative
  key is co-tempered.

`Facts.atMove` expresses the last assertion at the image of the inverse
image of this component under any additive equivalence `move`.
`Facts.singleton` constructs the negative comparison at that label from
an Aubert family with `Assigned` and `Star`, the common hypotheses of
`MixedAllFactors.Conditions`, and identification of the source negative
key with the original key of the family's swap. It transports the sign
square along the group equality of the swap and applies `Negative.ofFamily`.
The identification of keys is an additional hypothesis. No assertion
of co-temperedness of the whole mixed parameter is needed.
