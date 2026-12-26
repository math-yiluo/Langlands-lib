# Transport and complete returning fibres for orbit sums

`classicalFold_of_rootAction` deduces `ClassicalFoldStatement` from the
signed action assertions in `ClassicalTits.RootActionStatement`. It uses three of
them: the action of a signed permutation is injective, the positive coroots are
disjoint from their negatives, and a valid action preserves the signed coroots
$\Phi^+\cup-\Phi^+$.

Pair with the strictly decreasing vector $(n,n-1,\ldots,1)$. Its pairing
with each positive coroot is positive (`Coroot.height_pos`) by the four coordinate lists
$e_i-e_j$, $e_i+e_j$ $(i<j)$, $2e_i$ and $e_i$. The
Galois action of a standard Levi preserves the positive set, so positive labels
pair positively too. This separates the two signs (`ClassicalFold.disjoint`) and
shows that a signed coroot has a positive label exactly when it is positive
(`ClassicalFold.mem_labels`).

Negating a coroot negates its label (`ClassicalFold.fold_neg`), so the signed
labels are the image of the signed coroots (`ClassicalFold.signed`). An injective
relative signed map intertwines the Galois actions and hence preserves the test
for a fixed coroot. It therefore takes the label to the label of the image
(`ClassicalFold.step`).

`ClassicalFold.realize` constructs the two paths: the absolute path on the
positive coroots and the relative path on the labels, both with the actions of
the two signed maps. The facts above give the equivalence of the respective sign
tests for every signed starting coroot. Filtering the image gives each of the
four asserted images. Applying the same equivalence to each positive
representative of a returning label yields the full fibre identity.

`classicalFold` applies this calculation to `ClassicalTits.rootAction`.
