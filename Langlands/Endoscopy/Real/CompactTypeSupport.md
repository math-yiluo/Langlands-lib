# Compact types of the principal series and the extremal coefficient

`Langlands.Endoscopy.Real.CompactTypeSupport` supplies the spectral side of
the extremal compact comparison in
`Langlands.Endoscopy.Real.CompactExtremalCoefficient`. That module extracts
`a m` from `spectralCoeff L a (m + rho n)` under `Separated m L` and
`Supported m a`. `Langlands.Endoscopy.Real.CompactExtremalRestriction`
also needs `Growth a`. This module shows where these hypotheses come from.
Here `a k` is the trace of the normalized twisted intertwiner on the
multiplicity space of the type of highest weight `k`. It also shows that
the operator acts by a scalar on the type of highest weight `m`.

Coordinates and notation follow `CompactExtremalCoefficient`: weights
are `Weight n = Fin n → ℤ`, the positive roots are
$e_i-e_j$ for $i<j$ (`Root n`), $r=(n-1,\dots,0)$ (`rho`), and a
highest weight of $U(n)$ is a weakly decreasing (`Antitone`) weight.

## The mathematical setting

Let $\pi$ be the principal series of $GL_n(\mathbb C)$ whose inducing
characters have angular powers $m$, and let $K=U(n)$ with diagonal torus
$T$. The Iwasawa decomposition gives $B\cap K=T$, so
$\pi|_K\cong\operatorname{Ind}_T^K(z^m)$. Frobenius reciprocity
identifies $\operatorname{Hom}_K(V_k,\pi)$ with
$\operatorname{Hom}_T(V_k,z^m)$. Its dimension is the multiplicity of the
weight $m$ in the irreducible representation $V_k$ of highest weight $k$
(Knapp, *Representation Theory of Semisimple Groups*, Ch. I for Frobenius
reciprocity and Ch. VII for the compact picture of induced
representations). Kostant's multiplicity formula (Humphreys,
*Introduction to Lie Algebras and Representation Theory*, §24.2, Theorem
on p. 138) computes this multiplicity. Humphreys writes it as
$\sum_\sigma\operatorname{sn}(\sigma)\,p(\mu+\delta-\sigma(\lambda+\delta))$,
where the Kostant function $p$ of §24.1 (p. 136) satisfies
$p(-\nu)=\mathcal P(\nu)$. He states it for semisimple Lie algebras. For
$U(n)$ it follows from the case of $\mathfrak{sl}_n$, because the centre
acts by a scalar and both sides vanish unless $\sum_i k_i=\sum_i\mu_i$:

$$
 m_k(\mu)=\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)\,
 \mathcal P\bigl(\sigma(k+r)-(\mu+r)\bigr),
$$

where $\mathcal P(\nu)$ is the number of ways to write $\nu$ as a sum of
positive roots with nonnegative integer multiplicities. Humphreys uses the
half-sum $\delta$ of the positive roots. It differs from $r$ by a multiple
of $(1,\dots,1)$, which is $S_n$-invariant, so the formula is unchanged.

Let $\theta(g)=J\,{}^t\bar g^{-1}J^{-1}$ and let $T_\theta$ intertwine
$\pi\circ\theta$ with $\pi$. On $U(n)$ one has $\theta(k)=JkJ^{-1}$, and
$J^2$ is central. So $S=\pi(J^{-1})T_\theta$ commutes with $\pi(K)$ and
acts on each multiplicity space by composition. The compact character
expansion of the twisted character has the coefficients
$a(k)=\operatorname{tr}\bigl(S\mid\operatorname{Hom}_K(V_k,\pi)\bigr)$.

## Definitions

- `rootVector p` is the root $e_i-e_j$ and `rootCombination c` is
  $\sum_p c_p\,\alpha_p$ for $c:$ `Root n → ℕ`.
- `partitionCount ν` is $\mathcal P(\nu)$, the cardinality (`Nat.card`) of
  `{c // rootCombination c = ν}`. The set is finite by `partitionCount_le`
  below.
- `kostantMultiplicity k μ` is the right side of Kostant's formula. The
  sum runs over $\sigma$ with the weight $(k+r)\circ\sigma-(\mu+r)$. Since
  $(k+r)\circ\sigma=\sigma^{-1}(k+r)$ and
  $\operatorname{sgn}\sigma=\operatorname{sgn}\sigma^{-1}$, this is the
  same sum.
- `size v` is $\sum_i|v_i|$, and `growthConstant m` is
  $n!\,\bigl(n(|m|_1+2|r|_1)+n+1\bigr)^{\binom n2}$.
- Given a family `V` of finite-dimensional complex spaces indexed by
  dominant weights and endomorphisms `S k`, `typeCoefficient S k` is the
  trace of `S ⟨k, h⟩` for dominant `k`, and `0` otherwise.

## What is proved

Combinatorics of Kostant's formula:

- `sum_mul_rootCombination`:
  $\langle w,\sum_p c_p\alpha_p\rangle=\sum_p c_p(w_i-w_j)$.
- `dominates_add_rootCombination`: adding positive roots preserves
  `Dominates`. `dominates_comp_perm`: a dominant weight dominates each of
  its permutations. This is the rearrangement inequality
  `Monovary.sum_mul_comp_perm_le_sum_mul`.
- `dominates_of_kostantMultiplicity_ne_zero`: for dominant `k`, a nonzero
  `kostantMultiplicity k m` forces `Dominates k m`. A nonzero term gives
  $(k+r)\circ\sigma=(m+r)+\sum_pc_p\alpha_p$. Then
  $k+r$ dominates $(k+r)\circ\sigma$, which dominates $m+r$, and the
  common shift $r$ cancels.
- `rootCombination_eq_comp_perm_sub`: if $v$ is strictly decreasing and
  $\sum_pc_p\alpha_p=v\circ\sigma-v$, then $c=0$ and $\sigma=1$. To see
  this, pair with $r$. Each $\langle r,\alpha_p\rangle=j-i$ is positive,
  while rearrangement gives $\langle r,v\circ\sigma-v\rangle\le0$.
- `partitionCount_zero` ($\mathcal P(0)=1$) and
  `kostantMultiplicity_self`: for dominant `k`, `kostantMultiplicity k k = 1`.
  This is multiplicity one of the extremal weight.
- `le_of_rootCombination_eq` and `partitionCount_le`:
  $c_p\le n\,|\nu|_1$ for every $c$ counted by $\mathcal P(\nu)$. Hence
  $\mathcal P(\nu)\le(n|\nu|_1+1)^{\binom n2}$.
- `kostantMultiplicity_le`:
  `kostantMultiplicity k m ≤ growthConstant m * (1 + size k) ^ card (Root n)`.

Linear algebra:

- `norm_trace_le_finrank`: if $S^2=\varepsilon$ with
  $|\varepsilon|=1$ on a finite-dimensional complex space $V$, then
  $|\operatorname{tr}S|\le\dim V$. The proof chooses $s$ with
  $s^2=\varepsilon$. The operators $P=\tfrac12(1+s^{-1}S)$ and
  $Q=\tfrac12(1-s^{-1}S)$ are complementary idempotents with
  $S=s(P-Q)$. Their traces are the ranks of $P$ and $Q$, and these ranks
  sum to $\dim V$. No unitarity of $S$ is used.
- `eq_trace_smul_one_of_finrank_eq_one`: on a line, every endomorphism is
  its trace times the identity.

The coefficients, under the two hypotheses
`hdim : ∀ k, (finrank ℂ (V k) : ℤ) = kostantMultiplicity k.1 m` and
`hsq : ∀ k, ∃ ε, ‖ε‖ = 1 ∧ S k * S k = ε • 1`:

- `typeCoefficient_supported` (needs only `hdim`):
  `Supported m (typeCoefficient S)`.
- `typeCoefficient_growth`: `Growth (typeCoefficient S)`, with constant
  `growthConstant m`.
- `typeCoefficient_extremal` (needs `Antitone m` and `hdim`): there is $b$
  with `S ⟨m, hm⟩ = b • 1` and `typeCoefficient S m = b`.
- `typeCoefficient_extremal_spectral`: under `Separated m L`, `hdim` and
  `hsq`, the coefficients are supported and of polynomial growth. There
  is $b$ with `S ⟨m, _⟩ = b • 1`, `typeCoefficient S m = b` and
  `spectralCoeff L (typeCoefficient S) (m + rho n) = b`. The last
  equation uses `coefficients` from `CompactExtremalCoefficient`.

The twisted intertwiner, for a monoid homomorphism `π : G →* M`, a map
`θ : G → G` and `T` with `T * π (θ h) = π h * T` for all `h`:

- `commute_inv_mul_intertwiner`: if $\theta(J^{-1}gJ)=g$ and $J^2$
  commutes with $g$, then $\pi(J^{-1})T$ commutes with $\pi(g)$.
- `inv_mul_intertwiner_sq`: if $\theta(J^{-1})=J^{-1}$, then
  $(\pi(J^{-1})T)^2=\pi(J^{-2})\,T^2$.

## Inputs the module does not prove

1. The dimension formula `hdim`, with `V ⟨k, _⟩` the multiplicity space
   $\operatorname{Hom}_K(V_k,\pi)$ for dominant $k$. It
   combines $\pi|_K\cong\operatorname{Ind}_T^K(z^m)$, Frobenius
   reciprocity, and Kostant's multiplicity formula as a theorem about
   weight multiplicities of $U(n)$. The module defines the right side of
   Kostant's formula and proves facts about it. It does not prove that it
   equals a weight multiplicity.
2. The square `hsq`. By `inv_mul_intertwiner_sq`, $S^2=\pi(J^{-2})T^2$.
   With $J$ the signed antidiagonal matrix, $J^2=(-1)^{n-1}$ is central,
   so $\pi(J^{-2})$ is a central-character value of modulus one. $T^2$ is
   a scalar by Schur's lemma because $\theta^2=1$, and it has modulus one
   under the usual normalization of $T$. The module states the resulting
   condition on each multiplicity space as a hypothesis.
3. The identification of the coefficients of the compact character
   expansion of the twisted character with `typeCoefficient S`. These
   coefficients are the `a` in `RegularRestriction a χ` of
   `Langlands.Endoscopy.Real.CompactExtremalRestriction`.
4. The computation of the scalar $b$ by which $S$ acts on the type of
   highest weight $m$. It is not part of this module.
