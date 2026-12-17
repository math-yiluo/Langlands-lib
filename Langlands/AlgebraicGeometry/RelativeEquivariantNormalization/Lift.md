# Detecting lifts by two ordinary classifying maps

`relativeActionLift` proves `RelativeActionLiftStatement` assuming the
ordinary normalization moduli theorem. It gives two morphisms over $A$ from
the ordinary moduli space $B$ of $Y$ to the ordinary moduli space $D$ of
$W\times_X Y$. For a family classified by $t:S\to B$, the composites with
$t$ agree exactly when the family admits an equivariant structure. Moreover,
any cartesian arrow of the underlying families of equivariant objects
respects their actions.

The identity section makes $W\to X$ surjective. Both $W$ and its square
are finite étale surjective over $X$, so taking the product of the cover
with either preserves the required cover hypotheses. Apply ordinary
normalization moduli to both products, obtaining universal families $C$
and $C_2$. The construction retains the separatedness and finite type
properties of the parameter of $C$.

For the universal family over $B$, take its product with $W$ and form a
second family by twisting the target of this product by
$(w,y)\mapsto (w,w\cdot y)$. Classify the twisted and ordinary products
using $C$, in that order. Both classifying arrows are cartesian, and
`product_cart` and `cart_comp` show that their composites along $t$
classify the analogous products of the test family.

If those two composites agree, `cart_compare` gives a cartesian comparison
from the twist to the ordinary product over the identity of $S$.
`lifts_of_cart` extracts lifted translations. The construction
`Lifts.equivariantFamily` uses $C_2$ to verify the multiplication law by
uniqueness, so these translations give an equivariant structure. Conversely,
an existing action gives a cartesian comparison by `Lifts.cart`. Composing
it with the ordinary product's arrow into $C$ and applying uniqueness in
$C$ proves equality of the composites. Finally `Lifts.naturality` gives
equivariance for every underlying cartesian arrow by the same uniqueness
applied to the two possible orders of translation and change of parameters.
