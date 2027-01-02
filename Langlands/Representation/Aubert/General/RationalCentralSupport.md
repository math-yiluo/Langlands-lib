# Rational characters and the central shift

Let $G$ be connected reductive over a nonarchimedean local field $k$.
Write $H=G(k)$ and $Z=Z(H)$. Let $r$ be the rank of the group of
$k$-rational characters $X(G)$, defined as the dimension after tensoring
with $\mathbb Q$. Let $D_{H/Z}$ be the smooth dual with each coefficient
supported in a compact set times $Z$.

On smooth complex representations of $H$ of finite length,
`rational_regularExt_shift` proves that smooth regular Ext vanishes below
$r$ and that, for every $q\ge 0$, there exists a natural isomorphism
$$
\operatorname{Ext}^{r+q}_{\mathrm{reg}} \simeq R^q D_{H/Z}.
$$
The functors are derived in the full smooth category, then restricted
to the opposite of the finite-length subcategory. The representation
carrier universe is $\max(u+1,v)$ for $k$ in universe $u$ and arbitrary
$v$. This proves the vanishing in [the degreewise comparison](RationalBBK.md)
and reduces its remaining degrees to the functor on the right.

## Realizing a multiple of every integral functional

Fix a split component $s:A\to G$ using `GroupScheme.splitComponentStatement`.
By `GroupScheme.characterRestriction`, restriction $e:X(G)\to X(A)$
is injective with image of finite index $N>0$. The argument of
`RenardCartan.pow_index_mem_splitValuationImage` in
[the split component lattice bridge](../../Plancherel/SplitComponentLatticeBridge.md)
extends to arbitrary integral linear forms $f$ on $X(G)$ as follows.
For $\alpha\in X(A)$, evaluate $f$ on $e^{-1}(N\alpha)$, where the inverse
is taken on the image. This defines an integral linear form on $X(A)$.
The perfect pairing of the split torus realizes this form by a
cocharacter $c$. Apply $s$ to its uniformizer point to obtain $z\in Z$.
By `rationalCharacterValuation_map_uniformizerSection`, the valuation
of $\chi(z)$ equals the pairing of $e(\chi)$ with $c$, hence equals
$N f(\chi)$. This proves `central_valuation_multiple`.

## Coordinates for the shift

`rationalCentralCoordinates` takes a basis of $X(G)$, uses the locally
constant valuations of these basis characters as heights, and takes
the central points just constructed for the dual basis. The matrix of
heights on the points is $N$ times the identity. Vanishing on a basis
means vanishing on every rational character, so the common height kernel
is the rational norm kernel. Its intersection with $Z$ is compact by
`Plancherel.isCompact_rationalCommonNormKernel_inf_center`.

By `GroupScheme.rationalCharacterLattice` an integral basis exists, and
its cardinality is $r$ by the base-change formula for rank. The rational
point topology is second countable by `reductiveRationalPoint_secondCountable`,
so local compactness gives $\sigma$-compactness. Applying the
[central shift for regular Ext](../../Homological/CentralSupport.md)
to these coordinates gives both conclusions.
