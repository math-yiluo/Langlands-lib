# Equality in the first rank-two Hecke bound

`kpLineStabilizer ρ x` consists of group elements acting on the vector $x$ by a nonzero complex scalar. Commutators of elements of this subgroup fix $x$.

For a smooth isometric representation of $\mathrm{GL}_2$ over a $p$-adic field with residue cardinality $q$, `kpLineStabilizer_of_maximalHecke` takes a nonzero spherical vector which is an eigenvector of both standard Hecke operators of positive degree. If the first eigenvalue is $(q+1)c$ for $|c|=1$, the full group preserves the resulting line.

In the labelled decomposition of `StandardHeckeSum`, the two singleton subsets in rank two contribute $q$ and $1$ representatives respectively. Thus the average of their translates is $cx$. Each translate has norm $\|cx\|$, so the sum of the squared distances to $cx$ vanishes by expanding with the real inner product. Every translate equals $cx$. Removing the integral factors of a labelled representative shows that the first standard diagonal preserves the line. The top Hecke operator acts by the second standard diagonal itself by `standardHecke_cornerAction_last`, and isometry excludes a zero eigenvalue. The integral subgroup fixes the vector. The Cartan decomposition now finishes the argument since every diagonal with uniformizer exponents $l_0,l_1$ is the product of the two standard diagonals raised to $l_0-l_1$ and $l_1$.
