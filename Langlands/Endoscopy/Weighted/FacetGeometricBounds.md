# Geometric transport of the ambient Lie filtration

The motivating comparison is that of the positions for the leading centralizer and the ambient group in Waldspurger, *Endoscopie et changement de caractéristique*, §§5.1–5.2. For the general context of equivariant toral embeddings of buildings see Landvogt, *Some functorial properties of the Bruhat–Tits building*, Theorems 2.2.1 and 2.2.9. The following formulation in terms of root offsets is internal to the Lie filtration argument.

`Facet.SubsystemMotion.GeometricBoundsStatement` is a geometric intermediate statement for the bound in `Facet.SubsystemBoundsStatement`. It also applies to the change of coordinates in `Facet.FacetCrossExtensionStatement`. In both settings one compares two filtrations on the same Lie algebra over the separable closure $K$ of the local field. For the change of chart by $g$, the geometric mover in the original coordinates is $g^{-1}m$.

Let $S\subseteq R$ be the root sets of two compatible charts $M,C$ for a closed subgroup and the ambient group. Assume the ambient root vectors are normalized by words and the Waldspurger prime condition holds for a bound on the rank of the common character lattice. Suppose $u\in M.G(K)$ takes the subgroup filtration at $v$ onto that at $w$ at each rational depth, by its adjoint action.

The statement asks for rational offsets $q_a$ such that the image of the ambient filtration by the embedded $u$ is `rootBound C q`. At depth $d$ its toral evaluations have valuation at least $d$, and the coefficient of the root vector for $a$ has valuation at least $d-q_a$. The offsets agree with $w$ on $S$ and satisfy

$$
q_a + q_b \le 0 \quad (\alpha_b=-\alpha_a), \qquad
q_a + q_b \le q_c \quad (\alpha_c=\alpha_a+\alpha_b), \qquad
\sum_{a\in R}q_a \ge 0.
$$

These are precisely the inequalities used by `SubsystemMotion.exists_toral_of_root_inequalities` to reconstruct a toral point. They are motivated by the brackets of opposite root vectors, the brackets of root vectors with root sum and the preservation of volume by the adjoint action. The statement uses arbitrary toral endpoints and a geometric mover. Galois stability and character heights enter the subsequent comparison with the prescribed ambient endpoint.
