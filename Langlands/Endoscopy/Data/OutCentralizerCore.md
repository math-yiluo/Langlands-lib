# Centralizing elements of a twisted centralizer: the matrix core

The declarations live in the namespace `Langlands.Endoscopy.Data.OutKernel`. The module proves
`exists_mem_inv_mul_central`, the matrix statement behind the kernel of
$\mathrm{Aut}(G') \to \mathrm{Out}(G')$. The other results are the steps of its proof.

Throughout, $G \le \mathrm{GL}_n(\mathbb C)$ is a closed subgroup with Lie algebra
$\mathfrak g$ = `lieSubmodule G`, and $d$ is an invertible matrix with $d^m = 1$, $m > 0$, that
normalizes $G$. Write $\theta$ for `conjLin d`, $X \mapsto d X d^{-1}$, and $\mathfrak g^\theta$
for the $\theta$-fixed elements of $\mathfrak g$.

## Auxiliary facts

- `commutant G` is the real subspace of matrices commuting with every element of $G$.
- Conjugation by $d^k$ and by $d^{-1}$ normalizes $G$ (`pow_conj_mem`, `inv_conj_mem`). Hence
  $\theta$ preserves `commutant G` (`conjLin_mem_commutant`).
- If $G$ is stable under $g \mapsto g^*$, so is $\mathfrak g$ (`star_expUnit`,
  `conjTranspose_mem_lieSubmodule`). A matrix commuting with $G$ commutes with $\mathfrak g$
  (`commute_of_mem_lieSubmodule`). For unitary $d$, $\theta$ commutes with $X \mapsto X^*$ and
  preserves Hermitian matrices (`star_eq_inv_of_mem_unitaryUnits`, `conjLin_conjTranspose`,
  `conjLin_isHermitian`).
- `average d m X` is $\frac1m \sum_{j<m} d^j X d^{-j}$. It is $\theta$-fixed (`conjLin_average`)
  and lies in $\mathfrak g$ when $X$ does (`average_mem`). If $\theta X - X$ commutes with $G$, then
  so do $\theta^j X - X$ and $\operatorname{average}(X) - X$ (`conjLin_pow_sub_mem_commutant`,
  `average_sub_mem_commutant`).
- $U(n)$ is compact (`isCompact_unitaryUnits`). $\exp(-Y) = \exp(Y)^{-1}$ (`expUnit_neg`), and the
  exponential of a skew-Hermitian matrix is unitary (`expUnit_mem_unitaryUnits`).
- `complexLie 𝔤 h` views a real subspace stable under multiplication by $i$ as a complex subspace.

## The polar step: `exists_unitary_factor`

Assume that $G$ is polynomially defined and stable under $^*$, and that $d$ is unitary. Let
$c \in G$ commute with $\mathfrak g^\theta$, and let $z = c d c^{-1} d^{-1}$ be a central element
of $G$ lying in $G$. Then
$$c = u \exp(X_1) \exp(Z),$$
where $X_1 \in \mathfrak g^\theta$, $Z \in \mathfrak g$ commutes with $G$, $u \in G \cap U(n)$
commutes with $\mathfrak g^\theta$, and $d u d^{-1} u^{-1}$ is central in $G$.

Proof. Since $d c d^{-1} = z^{-1} c$, the positive element $P = c^* c \in G$ satisfies
$d P d^{-1} = v P$ with $v = (z^{-1})^* z^{-1}$ positive and central. Take logarithms
(`posLog`). Both $\log P$ and $\log v$ lie in $\mathfrak g$ (`posLog_mem_lieSubmodule`),
$\log v$ commutes with $G$, and injectivity of the exponential on Hermitian matrices
(`eq_of_exp_eq`) gives $\theta(\log P) = \log P + \log v$. Put $X = \frac12 \log P$, so
$q = \exp X = P^{1/2}$ and $\theta X - X = W := \frac12 \log v$ commutes with $G$. Then
$X_1 = \operatorname{average}(X)$ is $\theta$-fixed, and $Z = X - X_1$ commutes with $G$. Hence
$q = \exp(X_1) \exp(Z)$. The factor $u = c q^{-1}$ is unitary, because
$u^* u = q^{-1} c^* c q^{-1} = q^{-1} P q^{-1} = 1$. It commutes with $\mathfrak g^\theta$:
$\mathfrak g^\theta$ is $^*$-stable, so $c$ and $c^*$ commute with it, hence so do $P$ and its
square root $q$ (`commute_positivePower`). Finally
$d u d^{-1} u^{-1} = z^{-1} \exp(W)^{-1}$, which is central.

## The compact step: `exists_torus_factor`

Assume that $G$ is connected and stable under $^*$, that $\mathfrak g$ is stable under
multiplication by $i$, that $K = G \cap U(n)$ is connected, and that $d$ is unitary. Let
$u \in K$ commute with $\mathfrak g^\theta$ with $d u d^{-1} u^{-1}$ central in $G$. Then
$u = \exp(Y_1) \exp(Y')$ with $Y_1 \in \mathfrak g^\theta$, $Y' \in \mathfrak g$, and $\exp(Y')$
central in $G$.

Proof. The Lie algebra of $K$ is the skew-Hermitian part of $\mathfrak g$. The theorem
`exists_fixed_torus` (module `Langlands.Endoscopy.Data.OutFixedTorus`) gives a $\theta$-stable
maximal commutative subspace $\mathfrak t$ of $\operatorname{Lie}(K)$, a $\theta$-fixed regular
element $H_0 \in \mathfrak t$, and $Y \in \mathfrak t$ with $u = \exp Y$. Then
$\exp(\theta Y - Y) = d u d^{-1} u^{-1}$ is central in $G$, so it commutes with $\mathfrak g$.
`Langlands.Endoscopy.Data.OutTorusLattice.exists_fixed`, applied to the complex subspace
`complexLie 𝔤`, gives a $\theta$-fixed $Y_1 \in \mathfrak t$ such that $\exp(Y - Y_1)$ commutes
with $\mathfrak g$. Since $G$ is connected, $\exp(Y')$ with $Y' = Y - Y_1$ is then central in $G$
(`commute_of_forall_commute_expUnit`). Since $\mathfrak t$ is commutative,
$u = \exp(Y_1) \exp(Y')$.

## The core theorem: `exists_mem_inv_mul_central`

Combine the hypotheses of both steps: $G$ is closed, connected, $^*$-stable and polynomially
defined, $\mathfrak g$ is a complex subspace, $G \cap U(n)$ is connected, and $d$ is a unitary
matrix of finite order normalizing $G$. Let $G'$ be a subgroup containing $\exp X$ for every
$X \in \mathfrak g^\theta$. Let $c \in G$ commute with every element of $G'$, and let
$c d c^{-1} d^{-1}$ be an element of $G$ central in $G$. Then there is $g \in G'$ with
$g^{-1} c \in G$ central in $G$.

Proof. The element $c$ commutes with every $\exp(tX)$, $X \in \mathfrak g^\theta$, hence with
$\mathfrak g^\theta$. The polar step gives $c = u \exp(X_1) \exp(Z)$, and the compact step gives
$u = \exp(Y_1) \exp(Y')$. Take $g = \exp(Y_1) \exp(X_1) \in G'$. Since $\exp(Y')$ is central,
$g^{-1} c = \exp(Y') \exp(Z)$, which lies in $G$ and is central in $G$.

This is a matrix proof of the centralizer step in the kernel computation of Kottwitz and
Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.1, pp. 18–19: an element
of $\hat G$ that centralizes $\hat G'$ and fixes $\tilde s$ up to a central element lies in
$\hat G' \cdot Z(\hat G)$. The route here is different. It uses a polar decomposition, an
averaging argument, and a fixed torus in the compact form $G \cap U(n)$.
