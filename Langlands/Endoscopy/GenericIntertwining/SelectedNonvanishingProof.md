# A cutoff on the coarse quotient

`selectedNonvanishing` proves `SelectedNonvanishingStatement`. It gives a
sufficient criterion for the nonvanishing of the restriction of $R(w_2)$ used
in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §6.4, pp. 112–113, Lemma 6.4.3(1). When the finer induction splits
as a sum of two standard modules, a nonzero operator on the sum could vanish
on one summand. The proof constructs the test section in the domain of $j$,
so that its image belongs to the selected induction. The open cell, the
representatives and the convergent integral formula are hypotheses. The
image of the two-step composite in the lemma is a separate question.

## Shrinking the open cell

Write $a(y)=w^{-1}yw$ for $y\in N_E$ and let $q$ be the projection onto
$X=(wN_Dw^{-1}\cap N_E)\backslash N_E$. If $q(z)=q(y)$, then
$a(y)a(z)^{-1}\in N_D\subseteq Q$, so $Qa(y)=Qa(z)$ by `cell_class`.

Given an open neighborhood $U$ of $1$ in $N_E$, take an open set $V$ of $G$
with $U=N_E\cap V$. The products $pb$ with $p\in Q$, $b\in B$ and
$wbw^{-1}\in V$ form an open set by the open embedding hypothesis. Their
image in $Q\backslash G$ is an open neighborhood of $Q$ because the quotient
map is open. If $Qa(y)$ lies in this image, write $Qa(y)=Qpb$ and choose a
representative $z$ of $q(y)$ with $a(z)\in B$. Now $Qa(z)=Qpb$.
Injectivity of multiplication on $Q\times B$ forces $a(z)=b$ by
`opposite_unique`, so $z\in U$. This proves `shrink_cell`.

## Choosing the support

Since $j\ne 0$, some $jf$ is nonzero. By `exists_smoothInduced_eval_ne_zero`
there is an $x$ with $(jf)(x)\ne 0$. Right translate $f$ by $x$ to obtain
$f_0$. Equivariance of $j$ gives $v=(jf_0)(1)=(jf)(x)\ne 0$. Local constancy
makes $U=\{y\in N_E\mid (jf_0)(a(y))=v\}$ an open neighborhood of $1$.

In `cutoff_cell`, local finiteness gives an open neighborhood $W$ of $q(1)$
with finite measure. Apply `shrink_cell` to $U\cap q^{-1}(W)$. Since $Q$ is
closed, `exists_compactClopen_quotientNeighborhood` gives a compact clopen
neighborhood $C$ of $Q$ inside the resulting open set in $Q\backslash G$.
Put
$$
T=\{y\in N_E\mid Qa(y)\in C\},\qquad S=q(T).
$$
Continuity makes $T$ open, and openness of $q$ makes $S$ open. It contains
$q(1)$. Each class in $S$ has a representative in $U\cap q^{-1}(W)$, which
still lies in $T$ by `cell_class`. Thus $S\subseteq W$, and positivity on
nonempty open sets gives $0<\mu(S)<\infty$.

## Evaluating the integral

Apply `smoothQuotientCutoff` to $f_0$ on $Q\backslash G$, giving a section
$f_1$ equal to $f_0$ over $C$ and zero elsewhere. At $g=w$, `Lift.Realizes`
gives a descended integrand $F$ with
$$
F(q(y))=(jf_1)(a(y))=L(f_1(a(y))).
$$
On $S$ use the representative in $U\cap T$ to obtain $v$. Outside $S$ every
representative lies outside $T$, so linearity gives $L(0)=0$. Hence
$F=\mathbf{1}_S v$. The open set $S$ is Borel, so `hasIntegral_indicator_const`
gives its smooth weak integral as $\mu(S)v$. Closedness of the source Levi
supplies `compactCofinal`, which together with smoothness of $\pi$ gives
uniqueness of the representing vector. Consequently
$$
(J(jf_1))(w)=\mu(S)v\ne 0.
$$
This proves $c\,J(jf_1)\ne 0$ for every $c\ne 0$.
