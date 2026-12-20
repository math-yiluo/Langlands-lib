# Levi signs under subdivision of an endoscopic face

The coefficient in B. Xu, *On Mœglin’s parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, Proposition A.1, p. 948, (A.3), counts how many terms of the Jacquet comparison (A.2) on p. 947 give the same endoscopic parabolic. The source is `xu-2017-moeglin-parametrization-pdf`, SHA-256 `ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`.

## Rows and coefficients

In `Rows P Q`, use the following interpretation for Xu's formula.

* `P` indexes the $\theta$-stable standard parabolics of the ambient group. `ambient i` is $\dim (A_{P_i})_\theta$.
* `Q` indexes the standard parabolics of the endoscopic group. In a product one uses ordered pairs. `endoscopic j` is $\dim A_{P'_j}$.
* For $P_i=M_iN_i$, `Weyl i` indexes the double cosets $W_H\backslash W_{G^\theta}(H,M_i)/W_{M_i^\theta}$. `target i z` is the index of the standard parabolic $P'_z$ attached to the class $z$. Two different classes may have the same target.

`Signs` asserts for each $j$ that
$$
 \sum_i (-1)^{\mathrm{ambient}(i)}\#\{z:\mathrm{target}(i,z)=j\}
 =(-1)^{\mathrm{endoscopic}(j)}.
$$
The coefficients are viewed in $\mathbb C$ for evaluation of distributions. `Weighted` compares the sums after weighting with an arbitrary function $b:Q\to\mathbb C$. This is the version needed when $b(j)$ evaluates induction of the normalized Jacquet module at a fixed test. Regrouping gives this version from the coefficients, and testing with indicators gives the converse.

## A geometric sufficient condition

`LeviSignStatement` asks for that equivalence and for `Signs` under `Geometric`. The geometric criterion is an internal alternative to the Weyl group algebra argument in Xu. A `Subdivision` for $j$ specifies a relatively open convex region $U\cap L$ in a linear subspace $L$ of dimension `endoscopic j`, with $U$ open and convex in $\mathbb R^d$. The region must be nonempty. In the root interpretation $L$ is the split space of the endoscopic Levi and the strict inequalities of the standard face define $U$. The list `roots` cuts the region by linear hyperplanes. Repeated forms and forms vanishing identically on $L$ are allowed.

The labels are the pairs $(i,z)$ in `Fibre j`. Each label gives one point in the region. Every sign pattern occurring there must occur at a labelled point, and equal patterns at labelled points must imply equal labels. `cellSpace` intersects $L$ with the kernels of the forms that vanish at the point. The strict inequalities give a relatively open subset in this space, and `rank_eq` compares its dimension with `ambient i`.

The reason for this criterion is additivity of the alternating count under a cut. A hyperplane splitting a relatively open convex cell of dimension $r$ gives two cells of dimension $r$ and one of dimension $r-1$. Their contributions sum to $(-1)^r$. A hyperplane containing or missing the cell leaves one contribution. Iterating gives the coefficient at $j$.

The module states the criterion. In applying it to actual endoscopy one must still identify the admissible Weyl classes with the cells and check both ranks. Neither the row data alone nor the source citation provides those identifications in Lean.
