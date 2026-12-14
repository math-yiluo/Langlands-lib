# Separated neighborhoods above compact finite sets

For adelic rows over $\mathbb Q$, fix a real row $v$ and a compact set $K$
of finite rows. `exists_separatedRowCutoff` constructs an open neighborhood
$U$ of $v$ and an `IsSeparatedRowCutoff` equal to one on the image of
$U\times K$ under `joinRow`. In particular the same real neighborhood works
for all of $K$.

The proof uses `principalAdeles_discreteTopology` and
`principalAdeles_isClosed`. Together they imply that the nonzero principal
adeles form a closed subset. Hence `separatedRowPairs`, the relation
excluding such differences in every coordinate, is open. It holds between
any two rows with the same real part, since the real embedding of the
rationals is injective.

Apply the generalized tube lemma to two copies of the compact image of
$\{v\}\times K$. Intersecting the resulting neighborhoods gives an open
set on which all pairs satisfy this relation. Choose a compact neighborhood
inside it and apply the locally compact Urysohn lemma to get a continuous
compactly supported function equal to one on the compact neighborhood and
zero off the open set. Two points where this function is nonzero can differ
by a rational row only if each of its entries is zero. Finally the tube
lemma applied to the interior of the compact neighborhood supplies $U$.
