# A prescribed factor in a product quotient

Let $G,H$ be Hausdorff locally compact totally disconnected groups. Let $W$ be an admissible smooth complex representation of $G\times H$ of finite length. Suppose an admissible irreducible smooth $G$-representation $\rho$ is a quotient of $W|_G$. Then some admissible irreducible smooth $H$-representation $\tau$ gives a surjective product intertwiner
$$W\longrightarrow \rho\boxtimes\tau.$$

`StarProductQuotientStatement` allows separate universes for the groups and a common universe for representation spaces. The prescribed first factor is retained exactly. No particular residual constituent is prescribed.

This is a derived lemma for the cuspidal lifting step of the highest-derivative argument in [AGIKMS, Appendix C, Lemma C.3.1](https://arxiv.org/abs/2410.13504v3), pp. 170–171. For a Jacquet module, the first factor can be supplied by `StarCuspidalSliceStatement`. The argument uses the maximal isotypic quotient construction of `Langlands.Representation.Smooth.IsotypicQuotient` and the two-factor admissible factorization theorem.
