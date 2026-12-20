# The Lie product on the second torus

Let $j$ run over the [symmetric representatives](DiagramLieIndex.md),
with corresponding indices $i(j)$ of indivisible restricted roots. For
$Z$ on the second torus, `InRootFields` requires $j(Z)$ to belong to
the field of $i(j)$. Then `lieDeltaII` is

$$
  \prod_j \chi_{i(j)}\left(\frac{j(Z)}{b_{i(j)}}\right).
$$

This is the product of Kottwitz, *Transfer factors for Lie algebras*,
§5.7, p. 136, written with the dual value test for the complement of the
endoscopic roots. Its interpretation uses the identification of the
neutral roots with the endoscopic system, the orbit conditions in
`existsUnique_lieIndex` and suitable character and denominator data.
The algebraic product identity below needs only the indicated subset of
those conditions.

## Comparing the arguments

Assume characteristic zero, [the folding conditions](DiagramFolding.md)
and the centralizer sign description at $\epsilon$. If $i$ represents
$j$, its norm differential pairs with fixed cocharacters as $d$ times
$j$, where $d$ is the period for a single root and half the period for a
double. For the double, evenness follows from multipliability. The sign
at $\epsilon$ picks exactly this integer in `scale`. Thus `lieValue_eq`
uses `differential_eq` and cancels $d$ in the splitting field to identify
[the rescaled value](DiagramRootDifferential.md) with $j(Z)$ whenever
the differential on the first torus is given by the projection of $Z$.

For a diagram splitting and first coordinates $(x,y)$ giving that
differential, take $Z$ with second coordinates $(u x,(v y)_1,w)$.
`second_root` proves independence of $w$ by checking vanishing on
central cocharacters and extending to tensors. The splitting identity
at $w=(v y)_2$ now suffices for `lieValue_index` at every $w$.
Membership in the root field follows from the rescaled value itself.

## Comparing the products

Assume also that Galois preserves ambient restrictions, asymmetric
characters are trivial off zero, and `lieProduct` is nonzero. The last
condition follows from `lieProduct_ne_zero` under the regularity and
exponential hypotheses of [DiagramRootProduct](DiagramRootProduct.md).
`lieDeltaII_eq` applies the injective map $j\mapsto i(j)$. Every term in
the image agrees by the equality in its root field. Outside the image,
inactive terms equal $1$ by definition. Each remaining term is asymmetric
and has a nonzero argument since a zero argument would make the original
product vanish. Such a character also gives $1$.
