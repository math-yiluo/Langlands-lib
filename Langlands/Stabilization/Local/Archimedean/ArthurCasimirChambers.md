# The decomposition of $\mathfrak g$ attached to a chamber of a real Levi datum

For a real Levi datum `D : RealLeviDatum L H E` (`ArthurCoefficient.lean`)
and a chamber `S ∈ parabolics D.R D.a`, this module proves the hypotheses of
`Langlands.Stabilization.Local.Archimedean.ArthurDecompositionStatement` for
the triple $(\mathfrak p_{1,S}, A, \mathfrak u_{\bar S})$ =
`(D.P₁ S, D.A, D.V S)`:

- `isLieAbelian_A`: $A$ is abelian;
- `isCompl_P₁`: $\mathfrak g=\mathfrak p_{1,S}\oplus(A+\mathfrak u_{\bar S})$;
- `A_inf_V`: $A\cap\mathfrak u_{\bar S}=0$.

So Arthur's projection $\mu_S$ = `arthurProjection (D.P₁ S) D.A (D.V S)`,
which enters Arthur's constant `RealLeviDatum.arthurConstant`, is the
$\mathrm{Sym}(A)$-component of a unique decomposition. This is the
decomposition $U(G)=\mathfrak p_1U(G)\oplus\mathrm{Sym}(\mathfrak
a_{\widetilde M})U_{\bar P}\mathfrak u_{\bar P}\oplus\mathrm{Sym}(\mathfrak
a_{\widetilde M})$ of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, IX.1.6 (identifier
`moeglin-waldspurger-2016-twisted-stabilization-2`), for the parabolic
subalgebra of the chamber $S$. The declarations are internal lemmas in the
namespace `Langlands.Stabilization.Local.Archimedean.ArthurCasimir`, used in
the proof of `ArthurCasimirStatement` (`ArthurCasimirProof.lean`).

## Coordinates in a weight basis

For a weight basis $W$ (basis vectors $b_j$ of weights $\alpha_j$):

- `repr_lie`: the $j$-th coordinate of $[k,x]$ is $\alpha_j(k)$ times that
  of $x$.
- `mem_span_weights_iff`: $x$ lies in the span of the $b_j$ whose weight has
  a property $p$ if and only if every $j$ with a nonzero coordinate of $x$
  has $p(\alpha_j)$.
- `lie_eq_smul_iff`: $[k_z,x]=\lambda_z x$ for all $z$ if and only if every
  $j$ with a nonzero coordinate of $x$ has $\alpha_j(k_z)=\lambda_z$ for all
  $z$.

## Signs of roots on a chamber

- `inner_restrictedRoot`: $\langle r_{\mathfrak a},x\rangle=\langle r,x\rangle$
  for the orthogonal projection $r_{\mathfrak a}$ = `restrictedRoot D.a r`
  and $x\in\mathfrak a$.
- `IsPosOn D S χ` (`IsNegOn D S χ`): on $\mathfrak a$, $\chi$ agrees with
  $\langle r,\cdot\rangle$ (with $-\langle r,\cdot\rangle$) for some
  $r\in S$.
- `exists_regular_of_mem_parabolics`, `exists_pos_of_mem_parabolics`: a
  chamber is the set `posSet D.R h` of a regular $h\in\mathfrak a$, so all
  $r\in S$ are positive at $h$.
- `not_isNegOn_of_isPosOn`, `not_zero_of_isPosOn`, `not_zero_of_isNegOn`:
  the three cases are exclusive (evaluate at $h$).
- `neg_mem_R`: $-\alpha\in R$ for $\alpha\in R$ (the reflection of $\alpha$
  in itself).
- `zero_or_isPosOn_or_isNegOn`: every weight $\chi$ with
  $\mathfrak g_\chi\ne0$ vanishes on $\mathfrak a$, or is positive, or is
  negative for $S$. By `RealLeviDatum.root_restrict`, $\chi$ agrees on
  $\mathfrak a$ with $\langle r,\cdot\rangle$ for $r=0$ or $r\in R$. If
  $r_{\mathfrak a}\neq0$, regularity gives $\langle r,h\rangle\ne0$, so $r$
  or $-r$ lies in $S$.

## The spans of a weight basis

`zeroSpan`, `posSpan`, `negSpan` are the spans of the basis vectors whose
weights vanish on $\mathfrak a$, are positive, or are negative for $S$.

- `iSup_isPosOn_eq`, `iSup_isNegOn_eq`: the sums of weight spaces in
  `RealLeviDatum.P₁_eq` and `RealLeviDatum.V_eq` are `posSpan` and `negSpan`.
- `isCompl_zeroSpan`: $\mathfrak g$ = `zeroSpan` $\oplus$ (`posSpan` $+$
  `negSpan`), and `disjoint_posSpan_negSpan`. Both come from the partition of
  the basis indices (by `zero_or_isPosOn_or_isNegOn` and the exclusivity
  lemmas) and the linear independence of a basis.

## $\mathfrak m=\mathfrak m_1\oplus A$

- `onb`, `ιL`, `ι_eq_sum`: an orthonormal basis $(u_k)$ of $\mathfrak a$,
  the real-linear embedding $\mathfrak a\to\mathfrak g$, and the expansion
  of $\iota(y)$ in $(u_k)$.
- `B_onb`, `B_sum_onb`: $B(\iota u_k,\iota u_l)=\delta_{kl}$, from
  `RealLeviDatum.B_real`.
- `mem_A_iff`: $A$ consists of the complex combinations of the
  $\iota u_k$ (`RealLeviDatum.span_eq`).
- `mem_m₁_iff`, `disjoint_m₁_A`: the definition of $\mathfrak m_1$
  (`RealLeviDatum.m₁_eq`), and $\mathfrak m_1\cap A=0$, since an element
  $\sum_kc_k\,\iota u_k$ of $A$ that is $B$-orthogonal to
  $\iota(\mathfrak a)$ has all $c_k=0$.
- `exists_orthogonal_mem_A`: every $x$ has
  $a_0=\sum_kB(x,\iota u_k)\,\iota u_k\in A$ with $x-a_0$ orthogonal to
  $\iota(\mathfrak a)$.
- `A_le`, `lie_eq_zero_of_mem_cartan`, `isLieAbelian_A`: $A\subseteq\mathfrak h$,
  and $A$ is abelian because $\mathfrak h$ is.
- `mem_zeroSpan_iff`, `lie_A_eq_zero`: `zeroSpan` is the centralizer of
  $\iota(\mathfrak a)$, and it commutes with all of $A$.
- `zeroSpan_eq`: `zeroSpan` $=\mathfrak m_1+A$. An element $x$ of
  `zeroSpan` is $(x-a_0)+a_0$ with $x-a_0\in\mathfrak m_1$. Conversely,
  $\mathfrak m_1$ and $A\subseteq\mathfrak h$ centralize
  $\iota(\mathfrak a)$.

## The decomposition

- `isCompl_P₁`: with `P₁_eq`, `V_eq`, `zeroSpan_eq`, the claim
  $\mathfrak g=(\mathfrak m_1+\texttt{posSpan})\oplus(A+\texttt{negSpan})$
  follows from `isCompl_zeroSpan`, `disjoint_posSpan_negSpan` and
  `disjoint_m₁_A`.
- `A_inf_V`: $A\subseteq$ `zeroSpan`, which meets
  `negSpan` $=\mathfrak u_{\bar S}$ only in $0$.
