# A Jacquet cut for a product with three refined factors

`HasKPRankwiseJacquetLength` compares two composition lengths in `ℕ∞`.
Given block representations `π` on a shape `B`, a genuine covered-Levi
representation `τ` on `B`, and a refinement `S`, it equates the length of
the normalized relative Jacquet module of `τ` along `S` with the product
of the lengths of the normalized Jacquet modules of `π i` along `S i`.

`isIrreducible_leftProduct_of_rightJacquet` takes irreducible `X`, `Y`, and
`V` of positive ranks `p`, `q`, and `d`, and an irreducible normalized product
`X × Z` on `(p,q+d)`. The full normalized `(q,d)`-Jacquet module of `Z` is
a genuine metaplectic tensor of `Y` and `V`. The support of `V` is the
singleton containing its weak class, and the support of `X × Z` is that
singleton plus the remaining entries. All entries have rank `d`. At the
chosen scalar, the class of `V` has positive modulus `b` and every remaining
entry has modulus strictly greater than `b`.

The theorem assumes `KPProductCalculus`, `KPTensorFactorsFor`, and the
rankwise Jacquet length equality for the right refinement of `(p,q+d)`.
The length premise ranges over every inducing tensor witness for `(X,Z)`,
including its comparison and central character. Every normalized product
`X × Y` is then irreducible.

The two partitions `(p,q+d)` and `(p+q,d)` refine to the same three-block
Levi. The prescribed-factor comparison gives the source relative Jacquet
module as a tensor of `X`, `Y` and `V` on that Levi. The scalar cut selects
the part of least scalar modulus in the target Jacquet module. The
identity piece belongs to that part because its last factor is `V`.
The block-induction criterion gives irreducibility on the merged first
two factors.

This is the identity case of the geometric comparison of Kaplan, Lapid
and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Proposition 5.7, p. 1071, with the length and tensor comparisons of
Proposition 5.1, p. 1068. The use of a Jacquet module to shorten a factor
in a product follows the argument of Lapid and Mínguez, *On parabolic
induction on inner forms of the general linear group over a non-archimedean
local field*, Lemma A.6, manuscript pp. 48–49.
