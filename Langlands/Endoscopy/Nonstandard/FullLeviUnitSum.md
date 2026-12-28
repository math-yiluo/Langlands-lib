# The full Levi stable value in ordinary orbital integrals

Let $F$ be a nonarchimedean local field and $U$ a `StableLieFamily` for the
full set of roots. Let $b$ be a regular parameter and $X$ a toral point over
the separable closure with a chart of $U$ at $b$. Write $P$ and $m$ for the
integration data and measures of the full row at $b$.
`FullLeviUnitSumStatement` asserts

$$
 U.\mathrm{stable}(b) = q^{-v(\prod_\alpha X(\alpha))/2}
    \sum_{c \in P.C}\int_{G_{x_c}\backslash G}
        \mathbf 1_{P.U}(g^{-1}\cdot x_c)\,d\nu_c(g).
$$

Here $q$ is the residue cardinality, $v$ extends the normalized additive
valuation of $F$, $x_c=P.\mathrm{point}(c)$ and $\nu_c=m.\nu(c)$.
`LieSumData.unitOrbitalSum` denotes the sum on the right. The equality uses
the measures of the family as given, so it also applies after changing the
measure system. It makes no assertion of convergence beyond the definitions
of the integrals in Lean.

This is an internal reduction of the value identity in `LaurentHalfStatement`.
It isolates the contribution of the stable recursion, the Arthur weights and
the discriminant before comparing the ordinary orbital integrals with the
section formulation. The chart refers to the induced diagram of $U$, which
can use different names for the roots and a different character lattice.
