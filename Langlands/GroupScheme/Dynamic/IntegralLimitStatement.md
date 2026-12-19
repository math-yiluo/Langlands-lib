# Integral points of a dynamic parabolic have integral limits

This module states, and does not prove, `IntegralLimitStatement`
(namespace `Langlands.GroupScheme.Dynamic`).

## Statement

Let $R$ be a domain with fraction field $K$, let $G$ be a group scheme over
$K$ and let $M$ be an integral model of $G$ over $R$ (`IntegralModel R K G`:
an affine, flat group scheme over $R$, locally of finite type, with a supplied
identification `M.genericIso` of its generic fibre with $G$). Let
$\chi : \mathbb G_{m,R} \to M$ be a cocharacter and
$\lambda : \mathbb G_{m,K} \to G$ its generic fibre read through
`M.genericIso`, that is
`Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam`.

If $g \in G(K)$ lies in $M(R)$ (`M.integralPoints`) and has the limit $l$ in
the sense of `Dynamic.HasLimit lam g l` (the orbit map
$t \mapsto \lambda(t)\, g\, \lambda(t)^{-1}$ extends from
$\mathbb G_{m,K}$ to $\mathbb A^1_K$ with value $l$ at $0$), then $l$ also
lies in $M(R)$.

## Mathematical origin

The statement comes from the representability of limits by a closed
subscheme. B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive groups*,
2nd ed. (2015), source `conrad-gabber-prasad-2015-pseudo-reductive`,
Lemma 2.1.4 (printed p. 49), treats an affine scheme $V$ over a ring $k$
with a $\mathbb G_m$-action. The points $v$ for which
$\lim_{t \to 0} t.v$ exists are those of the closed subscheme $V'$ cut out
by the negative weight spaces of $k[V]$, and the formation of $V'$ commutes
with base change. For the conjugation action through a cocharacter, $V'$
is the dynamic parabolic $P_G(\lambda)$: B. Conrad, *Reductive group
schemes* (2014), source `conrad-2014-reductive-group-schemes`,
Theorem 4.1.7(1) and its proof (printed pp. 112–113).

Applied to $M = \operatorname{Spec} A$ with $\mathbb G_m$ acting through
$\chi$, the argument of that lemma reads as follows. The orbit map of the
$R$-point $g$ is a ring map $A \to R[t, t^{-1}]$. After base change to $K$
it factors through $K[t]$ because the limit exists. Since $R$ is a domain,
$R[t,t^{-1}] \to K[t,t^{-1}]$ is injective and
$R[t,t^{-1}] \cap K[t] = R[t]$. So the orbit map extends over
$\mathbb A^1_R$, and its value at $0$ is an $R$-point whose generic fibre
is $l$. Of the properties of an integral model only the affineness of $M$
enters this argument.
