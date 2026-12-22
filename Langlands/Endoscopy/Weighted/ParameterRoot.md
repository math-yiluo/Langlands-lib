# Root cocharacters of a dual torus

In the induced character construction of Mœglin–Waldspurger I.2.2, a
positive half of the embeddings of the root field determines which
cocharacter values enter the product. `DualRoot` records the continuous
cocharacters $r_i$ for an orbit, with the sign and equivariance rules
and trivial image under the torus differential. For a choice $g$ of
positive embeddings, `product` sends a parameter $x$ to

$$
  \prod_{i\in g^+} r_i(x_i).
$$

This is continuous when the target is a topological group, and its
image lies in the kernel of the differential. On parameters with
reciprocal opposite coordinates each term agrees with the term at the
opposite embedding. `Gauge.product_eq` then gives independence of $g$.
Changing the gauge by the projected Weil action and reindexing the
product proves equivariance on this subgroup.

On the defect of the negative section of the norm, the only terms
that remain are at positive $i$ with $w^{-1}i$ negative. For the input
$a$ on unordered pairs, each such term is $r_i(a_{w^{-1}i})$ by
`RootParameter.norm_defect`. The norm itself is continuous by its
coordinate formula.
