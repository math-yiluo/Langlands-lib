# Induction of weighted Shalika germs

`germInductionLaws` proves `GermInductionLaws` from
[`GermInductionStatement`](GermInductionStatement.md). The proof follows the
lemma of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.2.11 (pp. 274–275): the two sides of the induction
formula for weighted integrals are expanded in germs, giving expressions (1)
and (2), and they are compared. By II.2.12 and II.2.13 (pp. 275–276), the
endoscopic and stable cases have the same proof, with 1.15(1) or 1.14(ii) in
place of 1.7. In the Lean statement these cases differ only in the maps
supplied and in the choice of coefficient (`stable`), so one proof covers all
three.

The module imports `descentFlagLaws` from
[`DescentFlagProof`](DescentFlagProof.md) (MW II.1.7(5)) and
`eventually_eq_of_geometricAt` from
[`Langlands.Endoscopy.Weighted.OrbitalGermProof`](../../../Endoscopy/Weighted/OrbitalGermProof.md).

## Notation

The notation is that of [`GermLeviInterval`](GermInduction.md). An index of
the finite type $\Lambda$ stands for a Levi space between $R$ and $G$: the
top $\top$ is $R$, the bottom $\bot$ is $G$, and $l\le k$ means that the Levi
of $l$ contains that of $k$. Write $c^g_r(m,l)$ for `D.coeff stable g r m l`.
This is $d$ or $e$ of the split components `D.space` (and of the centers
`D.center`) when $g\le m$, $g\le l$, $m\le r$ and $l\le r$, and it is $0$
otherwise.

For the maps of the statement, write $s_{pk}$ for the constant term
`s p k`, so that its transpose $s_{pk}^t$ induces distributions from $k$ to
$p$. Write $J_{lk}$ for the weighted map `J l k` and $g_{lk}$ for the germ
map `g l k`. Let $\gamma^M=s_{m\top}^t\gamma$ and let
$$
 X_p(\gamma)=\sum_k c^p_\top(m,k)\,s_{pk}^t\bigl(g_{k\top}(\gamma)\bigr),
$$
which is `D.induced stable T s g m p γ`, the distribution $X^{L'}_M(\gamma)$
of II.2.11(2).

## The flag identity for the coefficients

The private lemma `product` states that for $l\le k$ and every $p$,
$$
 c^p_\top(m,k)\,c^\bot_k(p,l)=
 \begin{cases} c^\bot_\top(m,l) & \text{if } m\sqcap k=p,\\
 0 & \text{otherwise.}\end{cases}
$$

- If $p\le m$ and $p\le k$, all three coefficients are inside their
  intervals, since $\bot$ is least, $\top$ is greatest and $l\le k$. So they
  are the numbers $d$ (or $e$) of the corresponding subspaces, and
  `descentFlagLaws` applies to $G=$ `space ⊥`, $R=$ `space ⊤`,
  $M=$ `space m`, $L=$ `space l`, $K=$ `space k` and $P=$ `space p`. The
  required inclusions hold because `space` is monotone, which follows from
  its preservation of infima. By preservation of infima and injectivity,
  the condition $M\cap K=P$ of the flag identity is equivalent to
  $m\sqcap k=p$. In the stable case `descentFlagLaws` also needs
  $Z_G\le Z_P\le Z_M$, which holds because `center` is monotone, and
  $Z_K=Z_PZ_L$ whenever $d^G_K(P,L)\ne0$, which is the fixed-center
  hypothesis of `GermInductionLaws` for $p,l,k$. Only the stable case uses
  this hypothesis.
- Otherwise $c^p_\top(m,k)=0$, by the convention of zero outside the
  interval, and $m\sqcap k\ne p$, so both sides are $0$.

## Finite regrouping

`GermLeviInterval.regroup` states that for every complex vector space $V$
and every family $Y_{l,k}\in V$ that vanishes unless $l\le k$,
$$
 \sum_p\sum_k c^p_\top(m,k)\sum_l c^\bot_k(p,l)\,Y_{l,k}
 =\sum_l c^\bot_\top(m,l)\sum_k Y_{l,k}.
$$
Distribute the scalars and interchange the finite sums so that the sum over
$p$ is innermost. For $l\le k$, the flag identity shows that only
$p=m\sqcap k$ contributes, and the sum over $p$ of the products is
$c^\bot_\top(m,l)$. For $l\not\le k$, the vector $Y_{l,k}$ is zero. This
replaces the bijection between the sets $\mathcal B$ and $\mathcal A$ of
II.2.11: the sums run over all indices, and the zero coefficients remove
the terms outside those sets.

## Cancellation

The private lemma `cancel_proper` states that if two complex families on
the finite type $\Lambda$ have the same sum and agree at every index other
than $\bot$, then they also agree at $\bot$.

## Proof of `germInductionLaws`

Fix the data and the hypotheses. Since $\Lambda$ is finite, the hypotheses
that hold eventually for each index combine into one eventual statement
(`Filter.eventually_all`). These are induction of the integral at the lower
germs, for the pairs $(p,k)$ with $c^p_\top(m,k)\ne0$, and the induction
hypothesis $g_{pm}(\gamma^M)=X_p(\gamma)$ for $p\ne\bot$. Indices with zero
coefficient contribute no condition.

**Expression (2).** Eventually along $F$,
$$
 \sum_p J_{\bot p}\bigl(X_p(\gamma)\bigr)
 =\sum_l c^\bot_\top(m,l)\sum_k s_{\bot l}^t
 \bigl(J_{lk}(g_{k\top}(\gamma))\bigr).
$$
Expand $X_p(\gamma)$ using the linearity of $J_{\bot p}$. For each pair
$(p,k)$ with $c^p_\top(m,k)\ne0$, induction of the integral at the germ
$g_{k\top}(\gamma)$ rewrites $J_{\bot p}(s_{pk}^t\,g_{k\top}(\gamma))$ as
$\sum_l c^\bot_k(p,l)\,s_{\bot l}^t(J_{lk}(g_{k\top}(\gamma)))$. Then apply
`regroup` to $Y_{l,k}=s_{\bot l}^t(J_{lk}(g_{k\top}(\gamma)))$, which
vanishes for $l\not\le k$ because $J_{lk}=0$ there.

**Comparison at a test.** Fix $f$ in `(T ⊥).Q`. Eventually along $F$,
$$
\begin{aligned}
 \sum_p J_{\bot p}\bigl(g_{pm}(\gamma^M)\bigr)(f)
 &=J_{\bot m}(\gamma^M)(f)\\
 &=\sum_l c^\bot_\top(m,l)\,J_{l\top}(\gamma)(s_{\bot l}f)\\
 &=\sum_l c^\bot_\top(m,l)\sum_k J_{lk}\bigl(g_{k\top}(\gamma)\bigr)(s_{\bot l}f)\\
 &=\sum_p J_{\bot p}\bigl(X_p(\gamma)\bigr)(f).
\end{aligned}
$$
The first equality is the expansion for $M$ in $G$, which is expression (1).
The second is induction of the integral at $\gamma$. The third applies the
expansions of $R$ in each $l$ with $c^\bot_\top(m,l)\ne0$ to the constant
term $s_{\bot l}f$. The last is expression (2). By the induction hypothesis
the terms with $p\ne\bot$ agree on the two sides, so `cancel_proper` gives
$J_{\bot\bot}(g_{\bot m}(\gamma^M))(f)=J_{\bot\bot}(X_\bot(\gamma))(f)$, and
$J_{\bot\bot}$ is the identity. The set of $\gamma$ on which this holds may
depend on $f$.

**Finite-dimensional duality.** For every $\gamma$, both
$g_{\bot m}(\gamma^M)$ and $X_\bot(\gamma)$ belong to
`geometricAt (T ⊥) N`, and `LocalTests (T ⊥) N` is finite-dimensional.
`eventually_eq_of_geometricAt`, applied with the whole space as its set
`V`, lifts a finite basis of this local test quotient and intersects the
finitely many sets given by the comparison at the lifts. On the resulting
set of $F$ the two distributions are equal.

## Relation to the source

In II.2.11, MW expand both sides of 1.7 in germs and regroup the right side
by means of 1.7(5). Applying 1.7 again gives (2). Assuming the lemma for
$\tilde L'\ne\tilde G$ by induction, they subtract (2) from (1), which gives
$I^{\tilde G}(g^{\tilde G}_{\tilde M,\mathcal O^{\tilde M}}(\gamma^{\tilde
M})-X^{\tilde G}_{\tilde M}(\gamma),f)=0$, and conclude. The Lean proof
follows these steps. It encodes the bijection of 1.7(5) through zero
coefficients and sums over all indices. The phrase "assez voisin de
$\mathcal O$" becomes the filter $F$, and the neighborhoods of the germ
expansions may depend on the test. The last step of MW, from vanishing at
every test to equality of distributions on one neighborhood, is the
finite-dimensional duality argument above.
