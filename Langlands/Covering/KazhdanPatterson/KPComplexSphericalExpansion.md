# Spherical sections with replaceable complex factors

`KPComplexSphericalExpansion D S j k s` formulates a separation property for a submodule
of functions on the cover. For every set of places $X$, each member of $S$ fixed on
the right by the lifted level away from $X$ must lie in the complex span of members
with the same invariance and a product decomposition. On the finite cover times
the split complex group the product consists of a finite function $b$ and values at
$s_v$ of compact-finite flat families of types $k_v$. One may replace all these families
simultaneously by any others of the same types and realize the resulting product with
that same $b$ by another invariant member of $S$. This property isolates the section
expansion needed to use separate complex Jacquet integrals.

The module proves the underlying group identities for a totally imaginary field.
Write $q$ for `kpSplitComplexCoordinates`, $J$ for `kpAdelicComplexLift` and
$B(g)=gJ(q(g))^{-1}$ for `kpSplitFinitePart`. Under the local section identities,
$qJ$ is the identity by evaluation at each infinite place. The kernel of $q$ is
`kpFiniteAdelicCover`, so $B(g)$ lies in this subgroup. The projection of $J(x)$
has trivial finite part by the corresponding assertion for each local embedding.
Thus `kpCommute_archimedean_finite` gives commutation with $B(g)$, which proves
multiplicativity of $B$ using $g=B(g)J(q(g))$.

`exists_kpComplexCommonFactor` upgrades a product on the split group to one on the
whole preimage of the archimedean group. If $z$ has trivial finite coordinates then
$B(z)$ projects to the identity at every place, so it is the central image of its
left coordinate. Move this central element past the finite argument and apply
genuineness. This gives the common factor
$\varepsilon(B(z).\mathrm{left})\prod_v F_v(q(z)_v)$ simultaneously for all genuine
functions and finite factors realizing the prescribed complex factors $F_v$.
