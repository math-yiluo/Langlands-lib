# Pair counts and sign induction on the common packet table

`localAubertSign` proves `LocalAubertSignStatement`. It applies the sign
induction of AGIKMS §5.1 at occurrences of the common table. It uses the
specified bases and assumes the availability of `Reductions` for the
distinguished-element assertion.

The theorem is stated at all eight universe parameters of the statement and
for every coefficient datum `K : Option (Quadratic W)`. It therefore covers
both the tables without a coefficient extension (`K = none`) and the unitary
tables over a quadratic extension (`K = some q`), together with the duality
`U.R.dual` that each family carries.

The proof expands the multiset of all blocks. The two halves of the paired
part contribute the cardinality of the classes on one side, since the classes
on the other side are their duals. The sum of the weight strings of the good
blocks is stable under duality. `pairCount_classes` splits its count into the
sum of the half-lengths rounded down and the pair count of the middle weights.
All middle weights lie in the image of the bases, on which duality is the
identity. Applying `pairCount_fixed` twice identifies this last count with the
one for the identity involution. This retains repeated middle weights.

Evaluation at the distinguished element is the product of the generator
values at even lengths. Substitution of the exponent therefore identifies
`SignData.Star` with the required character equation. At a terminal
occurrence there are no paired blocks and the representation sign is one.
`cuspidal_sign` evaluates the product using the cuspidal chains. At every
other occurrence the reduction supplies an entry of strictly smaller weight.
Well-founded induction and `SignData.Step.star_iff` transport the equation
back to the original entry.
