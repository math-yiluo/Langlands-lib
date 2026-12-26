# Proof of the Proposition of MW IX.1.3: the coefficients of $\delta^G_M(z)$

## Statements proved

- `Langlands.Stabilization.Local.Archimedean.TwistedTorus.arthurOperatorStatement` proves
  `Langlands.Stabilization.Local.Archimedean.ArthurOperatorStatement`
  (`Langlands/Stabilization/Local/Archimedean/ArthurOperator.lean`).
- `Langlands.Stabilization.Local.Archimedean.TwistedTorus.operatorCoefficientsStatement`
  proves `Langlands.Stabilization.Local.Archimedean.OperatorCoefficientsStatement`, the
  conjunction of `StarOperatorStatement` (proved as `starOperatorStatement` in
  `StarOperatorProof.lean`) and `ArthurOperatorStatement`.

`ArthurOperatorStatement` has the following setting:

- $\mathfrak h$ is a split Cartan subalgebra of a finite-dimensional complex Lie algebra.
- $D$ are Levi data with $d\ge1$.
- $\sigma_0$ normalizes $\mathfrak h$, and $\tau(X)$ acts on $\mathfrak g_\chi$ by
  $\exp\chi(X)$.
- $e$ is a basis of $\mathfrak h$, $z$ is central in $U(\mathfrak g)$, and
  $z=\sum_{k,l}a_{k,l}(v)\Gamma_{\sigma_X}(Y_k\otimes B_l)$ are expansions at the regular
  points, where $X=\sum_iv_ie_i$.

It asserts that there are a finite set $s$ and functions $q_u$ with these properties:

1. $\delta^G_M(\gamma,z)\varphi(v)=\sum_{u\in s}q_u(v)\,\partial_{B_u}\varphi(v)$ for every
   $\varphi$ smooth on the regular set and every regular $v$.
2. On the regular set, $q_u(v)=P_u(X)/D_\star(\sigma_X)^{m_u}$ (`twistedRational`).
3. The frequencies of each $P_u$ lie in the root lattice and are $\sigma_0$-invariant.
4. For every real-regular $X_0$, every $X$ and all $\sigma_0$-fixed $Y_j$ with
   $\operatorname{Re}\chi(Y_j)\to\infty$ for the roots with $\operatorname{Re}\chi(X_0)>0$ and
   $\sigma_{X+Y_j}$ regular, $P_u(X+Y_j)/D_\star(\sigma_{X+Y_j})^{m_u}\to0$.

The hypothesis $\theta_P(\nu)\ne0$ of the statement is not used by the proof.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`. The Proposition is IX.1.3, printed p. 986
(PDF p. 426). Its proof is IX.1.6, printed pp. 992–994 (PDF pp. 432–434), and uses the Lemma of
IX.1.4 and the Lemma of IX.1.5.

The source argues in four steps:

- It writes $\delta^G_M(\gamma,z)=\sum_{k\ge1,l}c^G_M(Y_k)a_{k,l}(\gamma,z)\partial_{H_l,\star}$
  (formula (1)).
- It expands each $\partial_{H_l,\star}=\sum_Ub(U;\gamma,H_l)\partial_U$ by IX.1.4, giving
  $q^G_M(U;\gamma,z)=\sum c^G_M(Y_k)a_{k,l}(\gamma,z)b(U;\gamma,H_l)$ (formula (2)).
- It gets rationality from IX.1.5 (i) and (10).
- It gets the limit (3) from IX.1.5 (ii) for $k\ge1$ and from the convergence of the products
  of the $(1-(\alpha)(\gamma)\alpha_{\rm res}(t_j)^{n_\alpha})^{-m}$.

The Lean proof follows this route with three changes:

- The sum over $k$ is absorbed into the symbol coordinates $s_l(X)$ of
  `ArthurOperatorSymbol.lean`.
- Rationality with invariant frequencies comes from `symbolCoeff_mem`
  (`ArthurOperatorRational.lean`).
- In the limit, the unit vector $Y_{k_0}=1$ is handled by $c^G_M(1)=0$, so the basis $Y$ of
  the expansion in the statement may be arbitrary.

## Contents

Namespace `Langlands.Stabilization.Local.Archimedean.TwistedTorus`.

- `starOperator_eq_sum_rep`: the form of the Lemma of IX.1.4 before passing to positive
  roots. Let $R$ be a finite set of roots with
  $D_\star(\sigma_X)=\prod_{\rho\in R}(1-(\rho)(\sigma_X))$. Then
  $\partial_{S,\star}\varphi(v)=\sum_{u\in s}p_u(w(v))\,\partial_{B_u}\varphi(v)$ with
  polynomials $p_u$ in the variables $w_\rho=(1-(\rho)(\sigma_X))^{-1}$, $\rho\in R$. Its proof
  is steps 1–4 of the proof of `starOperator_eq_sum` (`StarOperatorProof.lean`).
- `starOperator_sum_smul`: $\partial_{\sum c_lS_l,\star}\varphi(v)=
  \sum c_l\,\partial_{S_l,\star}\varphi(v)$, through `operatorPolynomialₗ`.
- `inv_one_sub_eq_div`: $(1-c)^{-1}=c^{-1}/(c^{-1}-1)$ for $c\ne0$.
- `exists_tendsto_inv_one_sub_mul_exp`: $(1-c_0\exp f_j)^{-1}$ converges if
  $\operatorname{Re}f_j\to+\infty$ (to $0$, or to $1$ if $c_0=0$) or
  $\operatorname{Re}f_j\to-\infty$ (to $1$).
- `orbitSum_add`; `orbitSum_of_fixed`: $N_\chi(Y)=n_\chi\,\chi(Y)$ for $\sigma_0$-fixed $Y$.
- `twist_trans_torus`: $\tau(Y)\circ\sigma_X=\sigma_{X+Y}$.
- `exists_tendsto_inv_oneSub_twistRootValue`: $w_\rho(X+Y_j)$ converges for every root $\rho$.
  By `twistRootValue_torus`, $(\rho)(\sigma_{X+Y_j})=(\rho)(\sigma_0)\exp N_\rho(X+Y_j)$, with
  $\operatorname{Re}N_\rho(X+Y_j)=\operatorname{Re}N_\rho(X)+n_\rho\operatorname{Re}\rho(Y_j)$.
  Since $X_0$ is real-regular, either $\rho$ or $-\rho$ (`neg_mem_cartanRoots`) is positive
  at $X_0$, so this tends to $+\infty$ or to $-\infty$.
- `tendsto_symbolCoeff`: $s_l(X+Y_j)\to0$. Take the basis $Y'=$
  `unitBasis (rootSubmodule H)` and an arbitrary basis $B'$. By `symbolCoeff_eq_sum`,
  $s_l(X+Y_j)$ is a fixed finite combination of the coordinates of
  $\Gamma_{\sigma_{X+Y_j}}^{-1}(z)$ in $Y'\otimes B'$. The coordinates with $k\ne k_0$ tend to
  $0$ by `HarishChandraCoefficientsLimitStatement` (the second half of
  `harishChandraCoefficients`), applied to $\sigma=\sigma_X$, the points $Y_j$ (fixed by
  $\sigma_X$, since $\tau(X)$ fixes $\mathfrak h$) and $\tau(Y_j)$, with
  $\tau(Y_j)\circ\sigma_X=\sigma_{X+Y_j}$. The terms with $k=k_0$ have the factor
  $c^G_M(1)=0$ (`ArthurCasimir.arthurConstant_one`, which uses $d\ge1$).
- `arthurOperatorStatement` and `operatorCoefficientsStatement`.

## Proof of `arthurOperatorStatement`

1. `exists_starDiscriminant_torus_eq_prod` gives the set $R$. `exists_finset_symbolCoeff`
   gives a finite set $T$ with symbol $=\sum_{l\in T}s_l(X)B_l$ at every regular point.
   `starOperator_eq_sum_rep` applied to each $B_l$ gives finite sets $s_l$ and polynomials
   $p_{l,u}$. Put $p'_{l,u}=p_{l,u}$ for $u\in s_l$, and $0$ otherwise.
2. Set $Q_u(X)=\sum_{l\in T}s_l(X)\,p'_{l,u}(w(X))$ and $q_u(v)=Q_u(\sum_iv_ie_i)$, with
   $s=\bigcup_{l\in T}s_l$.
3. Expansion. At a regular $v$, Arthur's symbol of $a(v)$ is the symbol map of
   $\Gamma_{\sigma_X}^{-1}(z)$ (`arthurSymbol_eq_hcPreimage`), hence
   $\sum_{l\in T}s_l(X)B_l$. By `starOperator_sum_smul` and the expansions of the
   $\partial_{B_l,\star}$,
   $\delta^G_M(\gamma,z)\varphi(v)=\sum_{l\in T}\sum_{u\in s}s_l(X)p'_{l,u}(w(X))
   \partial_{B_u}\varphi(v)=\sum_{u\in s}q_u(v)\partial_{B_u}\varphi(v)$.
4. Rationality. Each $Q_u$ lies in
   `expFractions (twistDisc σ₀ τ) (invariantRootLattice σ₀ hσ₀)`: it is a sum of products of
   the $s_l$ (`symbolCoeff_mem`) and of polynomials in the $w_\rho$
   (`eval_inv_oneSub_twistRootValue_mem`). `exists_sum_exp_of_mem_expFractions` gives $m_u$
   and $P_u$ with $Q_u=P_u/D_\star^{m_u}$ on the regular set and frequencies in the invariant
   root lattice. These are conditions 2 and 3 of the statement.
5. Limit. Along $X+Y_j$, every point is regular, so the rational function is
   $Q_u(X+Y_j)=\sum_{l\in T}s_l(X+Y_j)\,p'_{l,u}(w(X+Y_j))$. Here $s_l(X+Y_j)\to0$
   (`tendsto_symbolCoeff`). The polynomial values converge, since the $w_\rho(X+Y_j)$ converge
   (`exists_tendsto_inv_oneSub_twistRootValue`) and polynomials are continuous
   (`MvPolynomial.continuous_eval`). So $Q_u(X+Y_j)\to0$.

## Dependencies

All in the same directory:

- `ArthurOperatorRational.lean`, `ArthurOperatorSymbol.lean` and `ArthurOperatorTorus.lean`.
- `StarOperatorProof.lean` and `StarOperatorExpansion.lean`: the calculus of
  $\partial_{S,\star}$.
- `HarishChandraCoefficientsProof.lean`: `harishChandraCoefficients`.
- `ArthurCasimirProjection.lean`: `arthurConstant_one`.

Also Mathlib's `MvPolynomial.continuous_eval` (`Mathlib.Topology.Algebra.MvPolynomial`) and
`Complex.tendsto_exp_comap_re_atBot`.
