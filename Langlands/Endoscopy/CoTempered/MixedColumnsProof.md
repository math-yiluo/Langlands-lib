# Reading the heads and the diagonal parameter

The theorem `mixedColumns` proves `MixedColumnsStatement` (module `Langlands.Endoscopy.CoTempered.MixedColumns`) from the finite characters and multisets in `MixedColumns.Families` and `MixedColumns.Inductions`.

## Reading lengths from weights

For a multiset $\varphi$ of pairs (label, length) and a fixed label $a$, let $m(n)$ denote the multiplicity of $(a,n,1)$ in `initialStrings` $\varphi$. A block $(a,l)$ contributes the weights $l-1,l-3,\dots,1-l$, so for $n\ge 0$ one has

$$m(n)=m(n+2)+\#(a,n+1).$$

Here the last summand counts the blocks $(a,n+1)$ of $\varphi$, with repetitions. `oneString` proves the identity for a single block by induction in steps of two on its length, separating the cases of length zero and one; for a block with another label both sides vanish. `recover` adds the identity over the multiset. Thus `readStrings` recovers a multiset from its weights when all its lengths are positive, the count of each $(a,n+1)$ being a difference of two weight multiplicities, and length zero being excluded by hypothesis.

## One column of a standard character

`entry` evaluates an agreement `Agrees E F I` at an irreducible representation of the target group: the coefficient of the induction at its table class is the multiplicity of the representation in the standard module. `supportEntry` uses that the classes of the target group are embedded by `tableFiber`, so every nonzero coefficient of the induction is the class of a representation of the target group with nonzero multiplicity in the standard module. `column` transfers the multiplicity one of the standard quotient (`MixedHead.Family.once`) to the natural coefficient at its class and splits off one copy. The remainder vanishes at the quotient, so by `MixedHead.Family.other` each of its constituents is tempered, and it has every property supplied for the tempered factors of this column.

## The upper heads and the diagonal parameter

Under the weight bound `Inductions.bound`, the source law `InitialBounded.Segment.source` gives, for each constituent $u$ of the full pair, a member of the scope with class $u$ whose parameter adds two copies of $(b,d)$ to that of $\sigma$. As the anchor of the upper fiber has the same parameter, `Reads.fiber` identifies this member with an occurrence of the upper packet. The proof chooses such an occurrence for each constituent of the full pair and uses the anchor elsewhere. The corresponding upper quotients are the heads: they are distinct on the support because `MixedHead.Family.distinct` holds and `tableFiber` is injective, and they are not tempered by `MixedHead.Family.positive`.

For a tempered constituent of the upper standard module other than its head, `Families.covered` gives a packet occurrence with that class. `diagonal` computes its weights by `Families.read` and `Families.weights`: they are those of the parameter of $\sigma$ plus two copies of $(b,d)$, together with one string of length $d$ and one of length $d-2$. Applying `readStrings` yields the parameter

$$\phi+3[(b,d)]+[(b,d-2)],$$

using that the string of length zero is empty when $d=2$, where `JacquetBlocks.added` contributes no block.

## Assembly

For the placement condition, `supportEntry` shows that every constituent of the upper induction lies on the upper group, so the relations `Families.family`, `Families.degree` and `Families.nonzero` between the two groups can be substituted, through `PacketTable.group_eq`, in the placement hypothesis of the statement. Applying `column` to the lower agreement `Families.base` and to the upper agreement `Families.higher`, and retaining the fields of `MixedColumns.Inductions`, gives `MixedComponentEndpointRow.Data` for the lower standard quotient.
