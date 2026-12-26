# Reindexing both sides of the Aubert assignment

`starBoundedFamily` proves `StarBoundedFamilyStatement`, stated in
[the restriction of the field models and Aubert family](StarBoundedFamily.md).
Let `U` be an Aubert family on a packet table `B` with degree bound `N`. Then
the restricted family `StarBounded.family U`, on the table
`StarBounded.table B N`, satisfies `AubertFamily.Assigned`,
`AubertFamily.Star` and `AubertFamily.Virtual` exactly when `U` does.

## What the restriction changes

`StarBounded.table B N` changes only the packets. An occurrence of its packet
at a key `x` is an occurrence of `B.packet x` together with a proof of
`x.G.degree ≤ N`. Its label and pairing are those of the underlying
occurrence. The parameters `B.P x` and the representation data are those of
`B`.

`StarBounded.family U` keeps the infinitesimal data `U.R` and the maps of the
duality `U.J`. In each row it keeps the swapped parameter, its temperedness,
the class equation, the comparison of component quotients and the weight
strings. So a row of the restricted family and the corresponding row of `U`
differ only in the occurrence type of the packet at the swap's original key.
The packet `AubertRow.packet` built by `coTemperedPacket` has the occurrences
of `Swap.old`, which are the occurrences at that original key. Its label is
the dual of the old label, and its pairing is the overlap character times the
old pairing. The overlap character depends on the parameter, `U.R.dual` and
the weight strings, all of which are unchanged.

## Forgetting the bound

For a key `x` with `x.G.degree ≤ N`, the private equivalence
`StarBounded.forgetBound` sends an occurrence of `(table B N).packet x` to
its underlying occurrence of `B.packet x`. Its inverse attaches the given
inequality, and both composites are the identity by definition.

Every row is indexed by such a key, since the degree bound
`h : x.G.degree ≤ N` is an argument of `AubertFamily.source`. The original
key `Swap.original` of the row's swap has the same group `x.G` as `x`. So `h`
also bounds its degree, and `forgetBound` applies at both keys of the swap.
Write `src` for `forgetBound` at the original key and `dst` for `forgetBound`
at `x`.

## The assignment

`AubertRow.Assigned` asks for a bijection from the occurrences of the
constructed packet to the occurrences of the packet at `x`. It must preserve
labels and pairings, as in `PairedPacket.Matches` with the identity
equivalences of labels and of component groups.

- Suppose `f` is such a bijection for a row of the restricted family. Then
  `(src.symm.trans f).trans dst` is one for the corresponding row of `U`. At an
  occurrence `j` its label and pairing equations are those of `f` at
  `src.symm j`.
- Conversely, suppose `f` is such a bijection for a row of `U`. Then
  `(src.trans f).trans dst.symm` is one for the restricted row. Its equations
  at `j` are those of `f` at `src j`.

In both cases the equations transfer unchanged. On each side the labels and
pairings are read off the underlying occurrences of `B`.

## The sign relation and the virtual character comparison

`AubertRow.Star` and `AubertRow.Virtual` quantify over the source occurrences
of `Swap.old`, together with a component and a test in the case of
`Virtual`. They do not involve the packet at `x`. Each side of their
equations is computed from the old label and pairing at the occurrence and
from data that the restriction does not change: the Arthur element of
`B.P x`, `U.R.beta`, the dual, sign and virtual character of `U.J`, and the
support condition and characters of `B.S`.

To deduce the condition for `U` from the restricted condition, evaluate the
restricted condition at the occurrence `⟨j, h⟩`, which attaches the bound to
`j`. For the converse, evaluate the condition for `U` at the underlying
occurrence `j.val`. In each case the two equations agree by definition.
