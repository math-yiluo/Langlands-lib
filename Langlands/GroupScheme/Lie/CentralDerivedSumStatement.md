# Tangent decomposition through a simply connected derived cover

Let $G$ be a connected reductive group over a characteristic-zero field $K$.
Take a closed inclusion $z:Z\to G$ representing the full scheme-theoretic center,
the derived inclusion $d:D\to G$, and a simply connected cover
$p:\prod_{i\in I} C_i\to D$ indexed by a finite type $I$. The assumptions on
$G,d,p$ are packaged in `IsSimplyConnectedDerivedCover d p`. The structure maps
of $G$, $Z$ and the $C_i$ are explicitly assumed affine.

`Lie.CentralDerivedSumStatement` asks that the map

$$
  (u,(v_i)_i)\longmapsto dz(u)+\sum_{i\in I} d(d\circ p\circ\iota_i)(v_i)
$$

give a $K$-linear equivalence from $\operatorname{Lie}(Z)\times
\prod_i\operatorname{Lie}(C_i)$ to $\operatorname{Lie}(G)$. Here $\iota_i$ is
`piFactorInclusionHom C i` and differentials are `targetMapLinear` on the
additive versions of the dual-number kernels. Each individual factor map is
injective. Its image commutes with the image of the center and with each
other factor's image for the Lie bracket.

This is an internal consequence of central torus surjectivity for reductive
groups, the finite center of the semisimple derived subgroup and the
characteristic-zero differential of an isogeny. The explicit sum and bracket
conditions allow the resulting spaces to be used as commuting summands in
`KottwitzKillingAssemblyStatement`. No simplicity assumption on the individual
factors is needed here.
