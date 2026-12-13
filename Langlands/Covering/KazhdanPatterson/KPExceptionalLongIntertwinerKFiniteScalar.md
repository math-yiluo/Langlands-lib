# Comparing the two normalizations of the long integral

Write $w_0$ for reversal and $z_{ij}=n(\nu_i-\nu_j)$ for $i<j$. Put

$$P_a(\nu)=\prod_{i<j}\Lambda_{ij}(a+z_{ij}).$$

Let $M_f$ be the long intertwining integral of the flat family through $f$ with the target height removed. Write $T_f$ for the result of removing the same height from the holomorphic normalized family $N$. For every nonempty open subset of the convergence chamber, `LongKFinite.comparison` gives a nonempty open subset of it and an entire function $q$ with $q(0)\ne 0$. On that smaller set, simultaneously for all smooth sections and all evaluation points,

$$P_1 M_f=P_0\,q T_f.$$

Choose completed functions $L_{ij}$ for the inverse characters. The completed functional equation gives entire nonvanishing factors $e_{ij}$ with $\Lambda_{ij}(z)=e_{ij}(z)L_{ij}(1-z)$ outside a discrete exceptional set. Take $q=\prod_{i<j}e_{ij}(z_{ij})^{-1}$.

The proof uses the generic line argument of `KPSelectedSphericalContinuation`. For each root impose the functional equation and analyticity of the two functions at $1+z$ and $1-z$, respectively. These conditions hold on a codiscrete set since both affine maps are continuous and injective. On the line with direction $i\mapsto i$ each root has nonzero slope. Every sufficiently small nonzero displacement satisfies all the conditions, and openness gives the desired neighborhood.

Reversal inverts precisely the positive roots. The defining equation of $N$ therefore has the product of the $L_{ij}(1-z_{ij})$ on the right. Replacing it by $P_0 q$ and removing the target height gives the identity without dividing by either completed product.
