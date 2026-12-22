# Unipotent support under enlargement of the set of places

`Langlands.Stabilization.Geometric.UnipotentProductSupportStatement` concerns
an enlargement `Y` of a coefficient case from $V$ to $S$. Write $c$ for an
orbital class at $V$ and $k$ for a bounded class on $S\setminus V$. The
unipotent subset `Γunip` is defined by the identity semisimple class modulo
the common central torus. The assertion has four parts.

1. If the orbital index of $c\times k$ is unipotent, so is that of $c$.
2. If $c\times k$ has elliptic index in `Γell` and the orbital index of
   $c$ is unipotent, the index of $c\times k$ is unipotent.
3. For any family `Y.SplitLifts`, the original factor of every lift has
   unipotent index.
4. Under `Y.EllipticInputs`, `Y.IdentityProducts` holds. Thus an indexed
   product of a unipotent basis label with a bounded class has unipotent
   index whenever the product has elliptic index.

These are support implications for the products in Arthur, *A stable trace
formula. I. General expansions*, §2, pp. 29–33. The first comes from
restricting a Jordan decomposition. In the other direction ellipticity
provides a rational representative. Its semisimple part lies in the
central torus if this can be detected at the original places, which
include the archimedean places. The last two assertions apply these
observations to the factorization in `SplitLifts` and the descent of
elliptic indices in `Enlargement.EllipticInputs` respectively.
