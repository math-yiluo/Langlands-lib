# Factoring the linear displacement determinant

Let $T$ be a finite set in a real inner product space $E$. Let $A(H)$ act linearly on a finite dimensional real vector space $V$. Suppose subspaces $W_\beta$ indexed by $\beta\in T$ span $V$, are stable under $A(0)$, and satisfy
$$A(H)x=e^{\langle\beta,H\rangle}A(0)x\qquad(x\in W_\beta).$$

`RealRootDeterminantStatement` asserts that all matrix coefficients of $A(H)$ are smooth and that there are a list $l$ of members of $T$ and globally smooth real functions $u,v$ on $E$ such that
$$\det(1-A(H))=\left(\prod_{\alpha\in l}\langle\alpha,H\rangle\right)u(H)$$
for every $H$, with $u(H)v(H)=1$ near zero. Repeated entries account for multiplicity. Even a zero vector is allowed in $T$, so the product may vanish identically. If $0\notin T$ the product is invertible at regular heights.

This is a derived linear step toward clearing the denominators in Arthur, *The local behaviour of weighted orbital integrals*, §3, pp. 236–237, (3.1). Applied to a radical action, the scalar $v$ converts the adjugate formula for the inverse of the linear displacement into a smooth numerator over `wallProduct` near zero. The reduction uses determinants on invariant subspaces and quotients, followed by the multiplicity at one in a one-variable polynomial. No direct sum or diagonalizability assumption is required. This refines the nonvanishing result on regular heights in `RealRootBlocksStatement` by describing the determinant on the walls as well.
