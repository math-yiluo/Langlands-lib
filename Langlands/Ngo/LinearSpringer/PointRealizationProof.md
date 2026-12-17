# Realizing the linear point model and its quotient action

`Langlands.Ngo.LinearSpringer.pointRealization` proves
[`PointRealizationStatement`](PointRealization.md) for every field $k$
and every monic polynomial $P$ over $R=k[[t]]$. Put $F=k((t))$,
$B=R[z]/(P)$ and $E=F[z]/(P_F)$, where $P_F$ is obtained by extending
coefficients to $F$.

Ngô describes the geometric points, the regular locus and the local
Picard group in [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
Publ. Math. IHÉS **111** (2010), §§3.6–3.6.1, printed pp. 45–46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The point calculation below needs neither the bound on the degree in
§3.6 nor separability of $P_F$. For $P=1$ the matrix has size zero
and the condition on a regular lattice is still expressed by an
isomorphism from $B$.

## The matrix and the lattice bijection

Put $n=\deg P$. In the power basis of $B$, let $\gamma$ be the matrix of
multiplication by $z$. Its characteristic polynomial annihilates $z$,
so is divisible by $P$. Both are monic of the same degree and hence equal.
The vector of coordinates of $1$ is cyclic over $R$, since every element
of $B$ is a polynomial in $z$. The cyclic vector criterion gives regular
reduction.

By [`springerLattice`](SpringerLatticeProof.md) there is an $F$-linear
isomorphism $\varphi:F^n\to E$ carrying $\gamma$ to multiplication by $z$.
The coset of $g$ belongs to the Springer fibre precisely when
$\varphi(gR^n)$ is an $R$-lattice stable under $B$. Choose a representative
of each coset and set $A([g])=\varphi(gR^n)$. Equality
of two transported lattices is equivalent to equality of the two original
lattices and hence of the cosets. This proves independence of the choice
and injectivity. Surjectivity is the existence part of `springerLattice`.

## The regular locus

The regularity criterion in `springerLattice` gives exactly the lattices
$Be$ for $e\in E^\times$. Multiplication by $e$ gives a $B$-linear isomorphism from $B$ onto
such a lattice, using injectivity of $B\to E$. Conversely the image $y$
of $1$ under a $B$-linear isomorphism $f$ generates the lattice, since
$f(a)=a f(1)$ for every $a\in B$. The $F$-span of $By$ lies in the
image of multiplication by $y$ on $E$. Since the lattice
spans $E$, this image contains $1$, proving that $y$ is a unit.

## The quotient action

Multiplication by a generic unit sends a lattice to a lattice by a linear
equivalence and preserves stability under $B$ by commutativity. These
permutations respect products. Each $b\in B^\times$ and its inverse preserve
every $B$-lattice, so the homomorphism descends through $E^\times/B^\times$.
Finally [`springerPicard`](SpringerPicardProof.md) gives a group
isomorphism $\Psi$ from $E^\times$ to the generic centralizer and a
bijection on cosets $[\Psi(e)]\mapsto[e]$. It gives the identity
$$
  \varphi(\Psi(e)gR^n)=e\varphi(gR^n).
$$
The right side is a $B$-lattice for every Springer point $[g]$, so
$[\Psi(e)g]$ is again a Springer point. Applying $A^{-1}$ gives
$A^{-1}([e]\cdot A([g]))=[\Psi(e)g]$.
