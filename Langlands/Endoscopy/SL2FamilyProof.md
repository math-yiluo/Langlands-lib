# Holomorphic families of $\mathrm{SL}_2$ sections: proof

`Langlands.Endoscopy.SL2.family` proves `FamilyStatement F χ` from
[SL2Family](SL2Family.md) for every nonarchimedean local field $F$ and every
continuous quasicharacter $\chi$ of $F^\times$. The statement collects
elementary properties of holomorphic families of sections behind the
continuation of the Jacquet integral and the intertwining operator in the
rank one computation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, pp. 58–59 (Proposition 2.7.3 and its proof). The
source recalls these continuations without writing out the properties
proved here; the argument below is the Library's own.

The proof uses the public results of [SL2TestModel](SL2TestModel.md):
`isSection_iff` (sections are the functions with
$f(m(a)n(t)g)=\chi(a)|a|^{s+1}f(g)$ and an open right stabilizer),
`test_isSection`, `test_chart` and the uniqueness clause of `testModel`.
Notation: $m(a)$, $n(t)$ and $\bar n(t)$ are `sl2Diag`, `sl2Upper` and
`sl2Lower`, and $u(b)=$ `chart b` has matrix
$\left(\begin{smallmatrix}0&-1\\1&b\end{smallmatrix}\right)$.

## Two matrix identities

`chart_mul_upper` gives $u(b)n(t)=u(b+t)$. For $b\ne0$, `chart_eq_lower`
gives

$$
u(b)=m(b^{-1})\,n(-b)\,\bar n(b^{-1}).
$$

Both are checked entrywise from `chart_matrix`.

## Local constancy and vanishing near infinity

Let $K$ be an open subgroup and $\Psi$ a function on $\mathrm{SL}_2(F)$ with
$\Psi(gk)=\Psi(g)$ for $k\in K$. Since $t\mapsto n(t)$ is continuous with
$n(0)=1$, $n(b'-b)\in K$ for $b'$ near $b$, and then
$\Psi(u(b'))=\Psi(u(b)n(b'-b))=\Psi(u(b))$. Thus $b\mapsto\Psi(u(b))$ is
locally constant (`chart_locallyConstant`). The target type is arbitrary,
which is used below for the function $b\mapsto(s\mapsto f_s(u(b)))$.

If moreover $f$ is covariant, right $K$-invariant and $f(1)=0$, then for
$b\ne0$ with $\bar n(b^{-1})\in K$ the factorization above gives
$f(u(b))=\chi(b^{-1})|b^{-1}|^{s+1}f(\bar n(b^{-1}))=0$, because
$f(\bar n(b^{-1}))=f(1)$ (`chart_vanish`). The set $V$ of $t$ with
$\bar n(t)\in K$ is a neighbourhood of $0$ (`lower_mem_nhds`). By
`IsValuativeTopology.hasBasis_nhds_zero'` it contains a ball
$\{v(x)<\gamma\}$ with $\gamma\neq0$. Outside the ball
$C=\{v(x)\le\gamma^{-1}\}$, compact by
`IsNonarchimedeanLocalField.isCompact_closedBall`, every $b$ is nonzero with
$v(b^{-1})<\gamma$, so $b^{-1}\in V$ (`exists_compact_inv_mem`). Hence the
chart restriction vanishes off $C$.

## The five assertions

1. *A section with $f(1)=0$ is a chart test.* By the two preceding
   paragraphs $\varphi(b)=f(u(b))$ is locally constant with support in the
   compact set $C$, so it is a Schwartz–Bruhat function. The uniqueness
   clause of `testModel` gives $f=$ `test χ s φ`
   (`exists_test_of_vanishing`).

2. *Chart tests form a family.* Each test is a section by `test_isSection`.
   If the lower left entry $c$ of $g$ vanishes, the test is $0$ at $g$ for
   every $s$. Otherwise the definition of `test` and
   $|c^{-1}|^{s+1}=|c^{-1}|^{1}\,|c^{-1}|^{s}$ give
   $T_s(g)=T_0(g)\,|c^{-1}|^{s}$ (`test_eq_mul`), an entire function of $s$
   (`test_analytic`). For a common stabilizer take $K_0\cap K_1$, where
   $K_s$ is an open right stabilizer of $T_s$ (`test_common_stabilizer`). For
   $k$ in it: if $T_0(g)=0$ then $T_0(gk)=0$ and both $T_s$ values vanish.
   If $T_0(g)\ne0$, the equalities at $s=0$ and $s=1$ give
   $|c(gk)^{-1}|=|c(g)^{-1}|$ as positive reals; real exponentials are
   injective (`absPower_eq_of_eq_one`), so
   $T_s(gk)=T_0(g)|c(g)^{-1}|^{s}=T_s(g)$ for every $s$.

3. *Every section lies in a family.* Let $\varphi_0$ be the indicator of the
   valuation ring $\{v(x)\le1\}$ (`integerTest`). The ring is compact and,
   by the ultrametric inequality, open and closed, so $\varphi_0$ is a
   Schwartz–Bruhat function with $\varphi_0(0)=1$. Put
   $t_s(g)=T_s^{\varphi_0}(g\,u(0))$, a family by 2 and 4, with
   $t_s(1)=\varphi_0(0)=1$ by `test_chart`. Given a section $v$ at $s_0$,
   $v-v(1)t_{s_0}$ is a section vanishing at $1$, hence equals
   `test χ s₀ ψ` by 1. The family $s\mapsto T^{\psi}_s+v(1)t_s$ equals $v$
   at $s_0$ (`exists_family`). Families are closed under
   $f+c f'$ (`isSection_add_smul`, `isFamily_add_smul`): the covariance is
   linear, sums of entire functions are entire, and stabilizers are
   intersected.

4. *Right translation by $h$ preserves families.* Covariance and
   analyticity are immediate. The conjugate subgroup
   $hKh^{-1}$, formed as `OpenSubgroup.comap` of conjugation by $h^{-1}$, is a
   common stabilizer, since $gkh=gh\,(h^{-1}kh)$
   (`isSection_translate`, `isFamily_translate`).

5. *Chart expansion.* Let $f$ be a family with common stabilizer $K$ and
   $f_s(1)=0$ for all $s$. The map
   $\Phi(b)=(s\mapsto f_s(u(b)))$ into functions $\mathbb C\to\mathbb C$ is
   locally constant and vanishes off the compact set $C$ obtained from $K$,
   for all $s$ at once. A locally constant map on the compact space $C$ has
   finite range (`IsLocallyConstant.range_finite`), so the range of $\Phi$ is
   finite. For each nonzero value $w$ the indicator of $\Phi^{-1}(w)$ is a
   Schwartz–Bruhat function, since it is locally constant with support in
   $C$. Then

   $$
   f_s(u(b))=\sum_{w\ne0} w(s)\,\mathbf 1_{\Phi^{-1}(w)}(b),
   $$

   indexed by `Fin n` through `Finset.equivFin`. Each coefficient $w$ is
   $s\mapsto f_s(u(b_0))$ for some $b_0$, hence entire
   (`exists_expansion`).

The expansion by fibres of $\Phi$ is one choice of finite expansion. Since
$u(b)n(t)=u(b+t)$, the function $\Phi$ is also invariant under translation
by the open additive subgroup $\{t : n(t)\in K\}$, which would give another.
