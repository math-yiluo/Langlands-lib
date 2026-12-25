# Recovering connected labels from the full pairing

`orderedFibers` proves `OrderedFibersStatement`. It uses the subgroup
$H$ of the full component group given by the image of the determinant
kernel under the quotient map. The inclusion of $H$ satisfies
`Generic.PresentsConnected` for an even orthogonal group. Take the label
set to be the finite range of the restrictions of the full characters to
$H$. The connected labeling is then injective by construction.

Suppose two occurrences have the same restriction. If the occurrences
are distinct, injectivity of the full pairing gives an element $s$ where
the characters differ. This element has determinant coordinate one,
and the two values are opposite since both are signs. For any other
such $z$, the characters agree at $s+z$. Multiplicativity and cancellation
of the nonzero value at $s$ show they are opposite also at $z$. On the
kernel they agree by hypothesis. Thus the second character is the first
multiplied by the parity character of the determinant. The weight law for
the given action and injectivity identify the second occurrence with the
image under the determinant permutation. Conversely that permutation
preserves every restriction. No case distinction on the determinant
coordinate is needed: if it vanishes identically, no point of
disagreement exists and the two occurrences coincide.

The character in `EvenAction` equals the one defined by the chosen
reflection since their values agree on both components. The action on
models realizes the determinant twist. Equivalence of the models detects
equality of irreducible classes, and multiplicity freeness turns equality
of classes into equality of occurrences. This yields the stated criterion
in terms of representation equivalence.

For the second part, the determinant action on the bounded table
`StarBounded.table` is the original one: the character and the twist are
unchanged, and the permutation and its inverse carry along the proof of
the degree bound. This gives the first bounded conclusion.
`TemperedInput` supplies signed pairings and injectivity of the labels at
the tempered key. The bounded pairing is bijective because the same bound
can be attached to every preimage given by `StarTablePairings`. Applying
the first part to the bounded table with these inputs gives the fiber
condition for every choice of reflections.
