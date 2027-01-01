# Counting rational Bruhat cells over a finite field

Let $G$ be a connected reductive group over a finite field $k$ of order
$q$. Choose a maximal split torus $i:T\to G$ and a generic cocharacter
$\nu$ of $T$. Write $P$ for its dynamic parabolic in $G$ and $W$ for the
relative Weyl group.

For $w\in W$, `weightedInversionNumber` is
$$
L(w)=\sum_{\alpha>0,\ w\alpha<0}\dim_k\mathfrak g_\alpha ,
$$
where the signs are determined by pairing with $\nu$ and
$\mathfrak g_\alpha$ is the adjoint weight space. The sum uses all
relative roots, including multiples when the root system is nonreduced.

`BruhatOrderStatement` asserts that
$$
\#G(k)=\#P(k)\sum_{w\in W}q^{L(w)} .
$$

This is a counting consequence of the rational Bruhat decomposition
in [Statement](Statement.md) and its
[cell parametrization](BruhatCellStatement.md). Indexing the cell by the
inverse of the Weyl class of its representative gives the above sign
convention in the [dimension formula](BruhatCellDimensionStatement.md).
The [split series](BruhatCellAffineSpaceStatement.md) yields the power
of $q$ in the count.
