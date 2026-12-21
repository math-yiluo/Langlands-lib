# A common permutation of the block labels

The comparison with a tempered packet in AGIKMS §6.3, pp. 105–106,
exchanges the Deligne and Arthur special linear factors. The same
exchange occurs on the residual parameter in §7. `FieldExchangeStatement`
gives a single operation on labels for all keys of a table.

Fix `StarFieldModels` and `PacketCoordinates` for the same table.
`M.Swapped b d` says that the field representative at label $d$ has
the dimension and conjugacy class of the representative at $b$ with
these two factors exchanged. Assume that such a $d$ exists for every
$b$. This closure condition concerns the actual field representations.
It specifies neither a permutation nor a choice on repeated occurrences.

There is an involutive permutation $s$ taking each $b$ to such a $d$.
At every key it exchanges the two special linear arguments in the
character formula and sends good labels to good labels. These two
conditions are `ExchangesAt`. Every permutation satisfying them at
all keys equals $s$. The result concerns the labels of isomorphism
classes, so it allows multiplicities in each presented parameter.
