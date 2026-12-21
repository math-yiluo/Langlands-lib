# A torus normalized by a finite-order automorphism of a compact matrix group

The declarations live in the namespace `Langlands.Endoscopy.Data.OutKernel`.

## Conjugation as a real linear map

`conjLin d` is the real linear map $X \mapsto d X d^{-1}$ on $M_n(\mathbb C)$ for
$d \in \mathrm{GL}_n(\mathbb C)$. It is multiplicative (`conjLin_mul`), preserves commuting pairs
(`conjLin_commute`) and is compatible with products and powers (`conjLin_mul_left`, `conjLin_one`,
`conjLin_pow_apply`). It commutes with the exponential: $\exp(d X d^{-1}) = d \exp(X) d^{-1}$
(`expUnit_conjLin`). So conjugation by an element that normalizes a closed subgroup $K$ preserves
the Lie algebra `lieSubmodule K` (`conjLin_mem_lieSubmodule`). `units_commute_iff` says that two
invertible matrices commute exactly when their underlying matrices do.

## The fixed torus

`exists_fixed_torus` makes these assumptions:

- $K \le U(n)$ is compact and connected, with Lie algebra $\mathfrak k$ (`lieSubmodule K`);
- $d$ has finite order ($d^m = 1$, $m > 0$) and normalizes $K$; write $\theta$ for `conjLin d`;
- $u \in K$ commutes with every $\theta$-fixed element of $\mathfrak k$.

It produces a real subspace $\mathfrak t$ with the following properties:

1. $\mathfrak t$ is a maximal commutative subspace of $\mathfrak k$ (`IsMaximalCommutative`, from
   `Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus`);
2. $\mathfrak t$ is $\theta$-stable;
3. $\mathfrak t$ contains a $\theta$-fixed element $H_0$ such that every $X \in \mathfrak k$
   commuting with $H_0$ lies in $\mathfrak t$;
4. $u = \exp(Y)$ for some $Y \in \mathfrak t$.

### Proof

Let $\mathfrak k^\theta$ be the subspace of $\theta$-fixed elements of $\mathfrak k$. Choose a
maximal commutative subspace $\mathfrak t'$ of $\mathfrak k^\theta$. Let $\mathfrak m$ be the
commutant of $\mathfrak t'$ in $\mathfrak k$. It is a real Lie subalgebra, because $\mathfrak k$ is
closed under commutators (`Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule`). It is
$\theta$-stable, because $\theta$ fixes $\mathfrak t'$ and preserves commuting pairs.

The restriction $\sigma$ of $\theta$ to $\mathfrak m$ is a Lie algebra endomorphism with
$\sigma^m = 1$. Its fixed points are central in $\mathfrak m$. Indeed, a fixed point $x$ lies in
$\mathfrak k^\theta$ and commutes with $\mathfrak t'$, so it lies in $\mathfrak t'$ by
maximality, and every element of $\mathfrak m$ commutes with $\mathfrak t'$. Kreknin's theorem in
characteristic zero (`Langlands.Algebra.Kreknin.isSolvable_of_pow_eq_one`) shows that $\mathfrak m$
is solvable. Its elements are skew-Hermitian (`conjTranspose_eq_neg_of_mem_lieAlgebra`), so
`commute_of_isSolvable` makes $\mathfrak m$ commutative. Every element of $\mathfrak k$ commuting
with $\mathfrak m$ commutes with $\mathfrak t' \subseteq \mathfrak m$, so it lies in $\mathfrak m$.
Hence $\mathfrak t = \mathfrak m$ is maximal commutative in $\mathfrak k$ and $\theta$-stable.

For item 3, `exists_regular_of_commute` gives $H_0 \in \mathfrak t'$ whose commutant in
$\mathfrak k$ equals the commutant of all of $\mathfrak t'$, which is $\mathfrak m$. It applies to
the commutative family $\mathfrak t'$ of skew-adjoint operators for the positive definite trace
form (`traceForm_pos`, `traceForm_commutator_skew`).

For item 4, let $K_u$ be the identity component of the centralizer $K \cap Z(u)$. It is compact and
connected, and it contains $u$. Indeed, `subset_expUnit_image_of_isCompact` writes $u = \exp(W)$
with $W \in \mathfrak k$, and the whole one-parameter subgroup $\exp(tW)$ lies in $K \cap Z(u)$.
Since $u$ commutes with $\mathfrak k^\theta$, the one-parameter subgroups of $\mathfrak t'$ also
lie in $K \cap Z(u)$, so $\mathfrak t'$ lies in the Lie algebra of $K_u$. Then
$\mathfrak s = \mathfrak m \cap \operatorname{Lie}(K_u)$ is maximal commutative in
$\operatorname{Lie}(K_u)$, and $u$ commutes with $\mathfrak s$. Finally
`exists_mem_expUnit_eq_of_commute`, applied in $K_u$, writes $u = \exp(Y)$ with
$Y \in \mathfrak s \subseteq \mathfrak t$.

This is the matrix form of the classical fact that a finite-order automorphism of a compact
connected Lie group preserves a maximal torus whose Lie algebra contains a fixed regular element.
`Langlands.Endoscopy.Data.OutKernel.exists_torus_factor` in
`Langlands.Endoscopy.Data.OutCentralizerCore` uses it.
