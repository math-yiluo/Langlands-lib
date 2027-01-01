# Bounding all ordered presentations at one parameter

This is a counting result for the [ordered presentations](LocalIntertwining.md)
used in the local intertwining relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §1.10, pp. 29–31](https://arxiv.org/abs/2410.13504v3).
Fix a key $x$ of a packet table $B$. Let $m$ count the target blocks with
multiplicities, $d$ count their distinct labels and $k$ count the good
occurrences. Assume `SemisimpleParameters` for the extension and `Presents`
at all keys of the table. Then `Presentation.finite_presentations` and
`Presentation.card_bound` give finiteness and the upper bound

$$
 \#(B.\mathrm{Presentation}(x))\leq
 \left(\sum_{t=0}^{\lfloor m/2\rfloor}d^t\right) k!.
$$

The bound includes the zero-length cases, every legal ordering, and all
legal placements of repeated labels. It can overcount, for example by
allowing arbitrary repetitions or ignoring the split even boundary in
its numerical expression.

`blocks_twice` expresses the target as the residual multiset plus two
copies of the removed list. Therefore $2t\leq m$ and each entry belongs
to the target support. `Choices` records such a length and ordered list.
The second coordinate of `code` records the placement equivalence as a
permutation of the $k$ good occurrences by first choosing an equivalence
in the opposite direction using equality of cardinalities.

For `code_injective`, equality of the first coordinates gives equality
of ordered lists, hence of multisets. The [reordering theorem](TerminalLists.md)
identifies the residual keys by cancellation, the degree and family, and
semisimple character rigidity. With residual key and ordered list fixed,
the domain of the placement is fixed. Cancel the auxiliary equivalence
to recover the placement itself. All remaining fields are propositions.
Counting the finite codomain now proves the bound, without restricting
any of the operators associated to a presentation.
