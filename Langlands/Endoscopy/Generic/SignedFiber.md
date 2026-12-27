# Fibers of signed power traces

Let $E/F$ be a finite extension in characteristic zero, with $F$-automorphism
$\sigma$ squaring to the identity. Write $S$ for the signed adjoint on matrices
of size $n+1$ and $Z$ for the lower unit shift. Fix scalars $u_j\in E$ and
degrees $0\le k_j\le n$ for $1\le j\le m$. Assume that every skew matrix
commuting with $Z$ is in the $F$-span of the $u_j Z^{k_j}$.

`SignedFiberStatement` says that for $S$-skew $X,Y$ the following two
conditions are equivalent.

* The $F$-valued traces $\operatorname{Tr}_{E/F}(u_j\operatorname{tr}(X^{k_j+1}))$
  and $\operatorname{Tr}_{E/F}(u_j\operatorname{tr}(Y^{k_j+1}))$ agree for every $j$.
* The ordinary $E$-valued traces of equal powers of $X,Y$ agree in degrees
  $1,\ldots,n+1$.

This is a linear algebra reduction for the trace fibers in the signed
regular slice calculation. It comes from testing the skew projections of
scalar monomials in the shift against the product trace form. The span
condition is imposed only at the shift. There is no regularity requirement
on $X,Y$ and no assertion about rational conjugacy.
