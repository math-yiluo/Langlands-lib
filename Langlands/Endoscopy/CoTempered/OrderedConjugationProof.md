# The signed chart, the lift and the Haar measure

`Langlands.Endoscopy.CoTempered.orderedConjugation` proves
`OrderedConjugationStatement`. The argument applies the signed cycle
construction to the GL part of the actual inducing group in the twisted
Levi identity of AGIKMS §1.10, pp. 30–31.

## Cycle signs and the lifted action

Apply `Tempered.signedCycles` to the inverse permutation. Apply its label
assertion with the identity involution to the packet labels. For the
recursion on changes of sign, apply its action formula to the constant
zero tuple with involution $x\mapsto x+1$ on $\mathbf Z/2$. Each flip
adds precisely its sign. Rearranging the resulting identity gives the
transport law in `OrderedProduct.Cycles`, including the last position.

Every coordinate in `Reads` is multiplicative since after transport it
is either the identity or a group automorphism. The shift and wrap
conditions of `HasSingleTransfer` describe the block action at successor
positions and at the last position, respectively. The original signed lift
reads the next position by the step relation. After transport along the
label equalities, two successive flips compose by addition of signs. The
transport law makes these signs agree with those of the block action
followed by the coordinate change. The signed lift acts trivially on the
residual coordinate by definition.

## Product Haar measures

Continuity of each occurring twist follows by inserting one entry in the
Levi, applying the lift that flips all entries, and projecting back to that
entry. An involutive continuous automorphism preserves Haar measure by
`RankinSelberg.measurePreserving_involutive_automorphism`. This gives the
claim for each transported entry.

Apply the measure comparison of `HasSingleTransfer` in each cycle. Flatten
the resulting iterated product over positions to the product on their
dependent sum. This comparison follows on rectangles from the finite
product formula and `Fintype.prod_sigma`, as in `Tempered.BlockRegroupingProof`.
Apply the entry comparisons and then reindex by `C.pos`. The composite
agrees with the given chart by evaluating at each image of a position.
