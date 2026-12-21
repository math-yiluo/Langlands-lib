# The auxiliary L-embedding for elliptic SL₂

`Langlands.Endoscopy.Cover.EndoscopicSL2.AuxiliaryStatement` specializes the
auxiliary embedding in Kaletha, *Covers of reductive groups and functoriality*,
§4.5, Proposition 4.5.1 and its proof, pp. 65–67, especially the formula
for $r_1$ and the parameter of $\mu_1$ on p. 67
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).

Use the norm-one torus of $E/F$ and the auxiliary torus
$H_1=\operatorname{Res}_{E/F}\mathbf G_m$, with map $y\mapsto y/\bar y$.
In the two geometric coordinates this map is $(a,b)\mapsto a/b$.
Its dual `dualHilbert` sends $z$ to $(z,z^{-1})$. The stabilizer $U$ of
the chosen embedding of $E$ fixes both coordinates. Its other coset
interchanges them. `AuxiliaryLGroup` uses this action and the product
topology. The base group $W$ may be any topological group with continuous
dense projection to the absolute Galois group as in `quadraticDatum`.

The pinned representative $n$ is `Data.SL2EllipticTorus.weylHom`, the
section of `Data.SL2EndoscopicGroup` in matrix coordinates. It is
multiplicative. Thus in these coordinates the auxiliary cochain $r_1$
is a continuous crossed homomorphism. For each such $r_1$ the statement
specifies a unique continuous injective homomorphism from the subgroup
of the actual matrix datum, with formula

$$
  (\operatorname{torus}(z)n(w),w)\longmapsto
  ((z,z^{-1})r_1(w),w).
$$

The untwisted choice $r_1=1$ is included. For $W=W_F$ the first
coordinate of $r_1^{-1}$ restricted to $U=W_E$ is the character used
in the induced-torus parameter calculation. The statement asserts its
continuity, multiplicativity and invariance under conjugation by the
auxiliary dual. It stops on the Weil side of reciprocity. In particular
the inverse in this formula belongs to the parameter of $\mu_1$.
