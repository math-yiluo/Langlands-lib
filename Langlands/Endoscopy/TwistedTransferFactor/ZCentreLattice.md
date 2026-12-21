# Extending the dual centre map of a z-extension

`Langlands.Endoscopy.TwistedTransferFactor.ZCentreLatticeStatement` asserts that the algebraic fundamental group of the source of a z-extension is finite free over the integers. Its map to the fundamental group of the target lifts through every surjective presentation. On complex points of the corresponding diagonalizable groups this gives a continuous extension of the dual map.

## Integral formulation

Let $H$ be a group scheme over a field $F$, let $E$ be a separable closure and let $1\to Z\to H_1\xrightarrow{p}H\to 1$ be a z-extension in the sense of `GroupScheme.ZExtension`. In particular both groups are connected reductive and the derived subgroup of $H_1$ is simply connected. Put $A=\pi_1(H_1)$, $B=\pi_1(H)$, computed using cocharacters over $E$. The map `CentreLattice.projection` is $p_*:A\to B$ from `AlgebraicFundamentalGroup.fundamentalGroupMap`.

For every abelian group $M$ and surjection $q:M\to B$ there exists an integral linear map $l:A\to M$ satisfying $ql=p_*$. Write $D(N)=\operatorname{Hom}(N,\mathbf C^\times)$ with the topology of pointwise evaluation. Then `CentreLattice.pull` gives a continuous homomorphism $D(l):D(M)\to D(A)$ with $D(l)D(q)=D(p_*)$. The definition uses the entire integral module $B$, so torsion characters are retained.

## Application over the splitting field

In the lattice description of dual centres, taking $M$ to be the character lattice of an ambient complex torus and $q$ the restriction to the old dual centre gives the extension to that torus used in the z-pair construction. Freeness here comes from the simply connected derived group and the integral quotient by the cocharacters of its maximal torus. The conclusion concerns the geometric lattices. It imposes no Galois equivariance on $l$ and does not construct a Weil group homomorphism.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 20–23, construction of the auxiliary extension over a splitting field. The statement for arbitrary presentations is a derived integral formulation.
