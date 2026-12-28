# From the untruncated quotient to based chamber tags

For a height block with chamber cells and unit labels $H$ of type `UnitCoeffLabels`, `Orbits` consists of triples $(c,j,x)$ of a class, a cell and a compact orbit label in that cell. Fix a base chamber $P$, a face $Q$, a subspace $L$, a lattice subgroup $\Gamma$ of the relative space and a truncation parameter $\xi$. The predicate `Survives` at a triple and $\gamma\in\Gamma$ tests whether $\gamma+\xi$ lies in the face body computed from the heights based at $P$ at the cell sample.

## The sign and the translates

By `survives_iff` any point in the cell gives the same test. Indeed the heights obtained by subtracting the height at $P$ coincide throughout the cell on every chamber, by the difference property of the partition.

Suppose the actual projected heights $Y_U$ have $Y_P=\gamma$ and $Y_U-Y_P$ agrees with the projected height difference at a point of the cell. For each chamber $U$ refining $Q$, the corresponding negative based height is $\gamma-Y_U$. Convex hull commutes with translation. Cancelling $\gamma$ gives `survives_hull`, which identifies the test with
\[
 \xi\in\operatorname{conv}_{\mathbb R}\{-Y_U:Q\subseteq U\}.
\]

For a class map $i$ to an abelian group $S$, `tagEquiv` orders the surviving pairs of triples and translates by $l=-i(c)$. The class condition in the resulting tag is $i(c)=-l$. The inverse forgets $l$ and reads the lattice element from the hit. The class condition recovers the forgotten index, so all compact labels and translates are retained with their multiplicities.

## The quotient

`decomposes` starts with an untruncated action and an equivalence from its twisted groupoid to the discrete triples times a category $D$. Suppose the action on the geometric points of a scheme embeds in this action by a `DegreeFibre.Restriction`. This includes surjectivity onto $\Gamma$, the degree kernel condition and the integral height translation law. The maps of groups and points must respect Frobenius and the height must be Frobenius invariant.

On the untruncated twisted objects, assume that the underlying point belongs to the image exactly when the triple and height satisfy `Survives`. Also assume that a lifting twist has index $-i(c)$ under the specified isomorphism from the scheme group's Frobenius coinvariants to $S$.

Apply `Restriction.twisted_equivalence` to obtain the surviving pairs times $D$. Compose with the discrete equivalence induced by `tagEquiv` and the identity on $D$. The formula for the first coordinate of the restriction equivalence and the hypothesis on lifting twists identify the new index on every object. This proves `TwistAverage.Decomposes` with the tags of `GlobalTwistFibres`. The original untruncated equivalence and the two tests on its objects are inputs to the proof.
