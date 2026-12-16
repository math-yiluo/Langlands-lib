# Co-tempered packet signs from Weil tensor presentations

This is a conditional calculation for the quadratic local Weil group in
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Corollary 4.4.5 and the proof of Theorem 5.4.1. It uses the component
presentation, the ordered splitting and the support condition of §1.6.

## From matrices to multisets

A `WeilDecomposition` specifies tensor presentations for the summands of
one parameter in a `WeilCatalog`. On the good occurrences it supplies
nondegenerate invariant pairings for the first Weil representations. For
each of the other pairs it supplies two tensor presentations of equal Arthur
length and an isomorphism of one first representation to the conjugate dual
of the other. All identifications with catalog entries are at the level of
GL Arthur classes.

The pairings give fixed Weil classes. Evaluating the tensor formula then
identifies the infinitesimal multisets on the good occurrences with the
weight strings for these classes. Equal catalog entries have equal
multisets. On the other pairs, conjugate duality reverses the weights and
identifies the two multisets after dualizing one of them.

## Signs and transfer

`WeilAubert` takes the old packet in the same component presentation, an
operation on labels, a sign on labels, and the virtual characters. Its
pairing hypothesis uses the pair sign on **all** blocks at the Arthur
element. Its character hypothesis identifies the virtual character on
supported tests with the signed character of the new label.
`WeilAubert.data` specializes the packet construction to these inputs and
the calculated weights.

* `sign_split` proves that the correction character at the splitting
  representative times the full pair sign is the product of the pair
  signs of the two twisted factors. The proof uses `sign_factor` on each
  side, then the correction formula with both halves of the non-good part.
* `generator` gives $1$ at an even length and $-(-1)^m$ at an odd length,
  where $m$ counts **good occurrences** with the same base class. This
  version assumes equal length parity at equal good base classes. It uses
  the middle weights and the overlap character on the component quotient.
* `ecr2` deduces the second character relation for the constructed packet
  if the two endoscopic packets are given by the corresponding constructions
  and the normalized virtual character sums satisfy transfer on matching
  tests with the required support. It substitutes `sign_split` into the
  distributional identity of `AubertData.ecr2`.

The packet and character hypotheses, existence of the tensor realizations,
and transfer of virtual characters are inputs to this implication.
