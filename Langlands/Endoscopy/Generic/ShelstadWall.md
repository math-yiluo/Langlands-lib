# Recovering the generic coefficient after coherent continuation

`ShelstadWallStatement` gives a sufficient criterion for the archimedean application of AGIKMS, Appendix D.1, p. 180. It follows the coefficient comparison in Shelstad, *Tempered endoscopy for real groups III*, Theorem 11.5 and Corollary 11.6 (internal pp. 41–42), proof of Theorem 11.5 (§13, pp. 49–52). There the discrete character identity is continued to a wall. Some summands disappear. Descent for the surviving generic member leads to a Levi group of type $(A_1)^r$ and the product calculation on p. 52. The linear map and tensor multiplicities below are a sufficient model of this comparison. The criterion does not claim that every continuation admits this particular model.

Take an archimedean tempered parameter $P$ with algebraic dual group, a presentation $C$ of its finite component group $S$, and a packet pairing $d$ on a finite nonempty index set $J$. Use Hilbert representations $R_a$ of a Lie group $G$, a specified Whittaker datum $w$ and the smooth vectors with the derivative topology. Genericity means a nonzero continuous Whittaker functional. Assume that there is a generic member. This is the existence input recalled on Shelstad's p. 42. No uniqueness is assumed.

Let $V$ be a complex space of tests mapped linearly to smooth compactly supported functions on $G$. Use a Haar measure on the full subgroup of $G$ and assume that $T_a\in V^*$ are the integrated operator traces for $R_a$ in the sense of `RealReductive.HasTraceOn`. For each semisimple $x$ in the parameter centralizer, assume a spectral expansion of the supplied transferred distribution
$$
 E_x=\sum_{a\in J}\operatorname{tr}(d.\rho_a(C.\mathrm{proj}(x)))\, T_a .
$$
This uses the identification of the given pairing with transfer coefficients. All contributions from other forms must have been accounted for before using this identity. In particular it is a spectral input for the real group. It is not used to establish any nonarchimedean character relation.

For each such $x$ and each generic $a$ suppose a `WallModel` with the following properties is given. Its map $L$ acts linearly on distributions on $V$ and evaluates their continuations after descent on product tests $f=(f_b)_{b<r}$, where $f_b\in U_b$. Each factor has a finite independent family of forms $\theta_{b,k}$ indexed by $K_b$, with a designated label $k_b^0$.

* `Continues` requires $L(T_j)(f)=\sum_k m(j,k)\prod_b\theta_{b,k_b}(f_b)$, where $k$ ranges over all label tuples. The complex coefficients at $k^0$ are one for $j=a$ and zero for every other $j$. This is a hypothesis on the continuation of **individual** characters. The other coefficients may vanish or have multiplicities.
* `Factors` requires $L(E_x)(f)=\prod_b\sum_k(-i)(-1)(-i)\epsilon_{b,k}\theta_{b,k}(f_b)$, with $\epsilon_{b,k_b^0}=1$. This encodes the rank-one normalization on p. 52. Only the distinguished value is prescribed for each family of complex weights. The empty product is allowed.

The conclusion is `ContinuousConjecture` for $w$, the given actions on smooth vectors, and $d$. The hypotheses do not require rebasing the labels at an already chosen generic index, or an identification with all irreducibles of $S$. Realizing the spectral identity, constructing the continuation and descent, verifying the rank-one input and proving existence of a generic member are external to the criterion.
