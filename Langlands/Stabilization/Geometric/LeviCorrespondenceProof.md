# Proof of the change of Levi family

`leviCorrespondence` proves `LeviCorrespondenceStatement`. This is the
passage between (10.8) and (10.9) in Arthur, *A stable trace formula I.
General expansions*, pp. 134–135.

Each map from Levi labels to common classes is onto. Indeed the orbit
identified with a fibre contains its marked point. The set of classes
is therefore finite since the quasi-split Levi labels form a finite set.

On a matching Levi \(R\), choose a Levi \(M\) of the inner form in the
same class. For each datum, the products of stable coefficients and
local values are pulled back along the given bijection of stable indices.
Their support is contained in the inverse image of a finite set under
an injection. For a nonmatching Levi, Theorem 9.1 in the form
`VanishingInput` makes all these products zero. In the quasi-split case
the support for the \(S\) term lies in the union of this support and
the one for \(B\), by `LocalFormula`.

`split_B` now distributes subtraction through the stable-index sum and
the two finite sums. For the \(I^{\mathcal E}\) contribution,
`restrict_I` inserts the indicator of the matching set using the same
vanishing input. Reindexing first the data and then each stable basis
gives equality of the aggregate and the corresponding `LeviRows.sum`.
Choose a Levi of the inner form over each common class and take its sum
as the value of the class. Comparing through a quasi-split representative
shows that every other Levi of the inner form in this class gives the same
value. Apply the relative Weyl group part of `leviRearrangement` to this
function on the finite set of classes. This replaces the quasi-split Weyl
ratios by those of the inner form, leaving the subtracted stable term
unchanged.
