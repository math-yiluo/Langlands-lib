# Stable Levi families at a singular global distribution

Arthur, *A stable trace formula III. Proof of the main theorems*, §2, (2.9)
and p. 26, and §3, (3.12)–(3.14), motivates the following compatibility
calculation. It concerns one datum and one global basis element $\delta$.
The source family uses a group scheme morphism $m$ and endoscopic height
spaces $a_v$. The Levi quotient uses a global Levi embedding $l$ with
compatible central and height data. These are separate inputs.

For each place let $D_v$ be the local geometric distributions on the block
of $\delta$. The family is indexed by all tuples $j\in\prod_v D_v$.
`BlockMatch` requires the local base entry on $J_i$ to be evaluation of
$b_i$ by $j_i$. The weighted exceptional entry must be evaluation of $d_v$
by $j_v$. Its domain is $J_v$ for an auxiliary family and the intersection
of $J_v$ with the local transfer kernel for a principal family. In particular
the exceptional comparison includes the coefficient of the tuple with one
full Levi, with the inverse kernel order in the principal case.

`blockFamily_product` takes a product with each factor in $J_i$ and at least
one unstable factor. The stable splitting of `StableFamilyData` applies to
every tuple. Stability of the lower terms supplies the vanishing condition
for the missing principal summands. The two comparisons then identify the
whole tuple of values with `blockValues` on the sum of place classes.
`blockFamily_values` extends this equality to the intersection with the
global transfer kernel for any linear Levi map $g$ with that product rule.
The proof pulls the kernel of the difference back to the ambient test space
by the subtype inclusion and uses the product description of the intersection.

`blockFamily` composes the tuple expansion with one extension, obtained from
`block_factor`, of the functional induced by $\delta$ on the image of
`blockValues`. By `blockFamily_extension` every such extension on the unstable
source gives precisely the singular Levi evaluation at $g(x)$. This requires
no product decomposition of $\delta$. No independence on the rest of the
source space is asserted. The weighted family hypotheses and the local
comparisons remain inputs to this calculation.
