# Principal orbit transport at a strict level

`PrincipalCuts.Descent.strictOrbit` proves `StrictOrbitStatement` from
[`LocalPrincipalStrict`](LocalPrincipalStrict.md). This is an internal
application of the contracting double coset theorem to the transport
criterion of [`LocalPrincipalTransport`](LocalPrincipalTransport.md).
Strict contraction, Levi separation and the class correspondence are
hypotheses. In particular the isomorphism of full centralizers and the
compatibility of their measures come directly from `Corresponds`.

Write $i$ for the chart embedding, $L=i(M)$, $N$ for the radical,
$a=zh$, $t=i(a)$, $V=i^{-1}(K)$ and $r=\operatorname{root}(a)>0$.
Use $x^q=q^{-1}x\theta(q)$ in $G$ and the analogous convention with
$\tau$ in $M$. The chart's right action law at $1$ and `inclusion` give
$\theta(i(m))=i(\tau(m))$. Thus $L$ is twist stable, as is $V$ since
the filtration makes $K$ twist stable.

## The two supports and their conjugators

By right invariance the Haar scaling character of each group is trivial.
The normalized indicators in `Jacquet.DeepLevel.coset` therefore give
constant values $c=r^{-1}/\mathrm{vol}_G(K)$ on $Kt$ and
$d=1/\mathrm{vol}_M(V)$ on $Vh$ for the weighted ambient test and the
base test, respectively. The open compact levels have positive finite
measure. Centrality of $z$ gives
$$
 i(zm)=i(mh^{-1})t,\qquad i(zy)^{i(p)}=i(zy^p).
$$
The first equality identifies the inverse image of the ambient support
under $m\mapsto i(zm)$ with the base support.

The subgroup `inside` in $G$ and its inverse image in $M$ are
$$
 J=\{k\in K:t\theta(k)t^{-1}\in K\},\qquad
 U=\{p\in V:a\tau(p)a^{-1}\in V\}.
$$
Both are open and closed in their respective compact levels. For $k\in J$
and $w\in Kt$, the product
$w^k t^{-1}=k^{-1}(wt^{-1})(t\theta(k)t^{-1})$ belongs to $K$.
The two displayed identities for $i$ transport this stability to $Vh$
under $U$. These observations give the two `Piece` conditions.

In `reduce_to_levi`, suppose $w=x^q\in Kt$. The level $K$ is compact
by hypothesis and $K\cap L=i(V)$ is the continuous image of the compact
level $V$. Applying
`Jacquet.StrictIwahoriFiltration.doubleCoset_eq_twistedLeviSaturation`
to $w\in KtK$ gives
$w=b^{-1}tm\theta(b)$ with $b\in K$ and $m\in K\cap L$. Put
$\ell=\theta^{-1}(m)$ and $k=\ell b$. Then $\ell\in K\cap L$ and
$$
 w=(\ell t)^k,\qquad t\theta(k)t^{-1}=\ell^{-1}k(wt^{-1})\in K.
$$
Thus $k\in J$ and $x^{qk^{-1}}=\ell t$. Writing $\ell=i(v)$ gives
$v\in V$ and $\ell t=i(zvh)$. This proves the forward orbit implication.
The inverse image identity gives the converse.

Now suppose $x^s=i(zy)$ as in `Corresponds`, and choose $p$ with
$y^p\in Vh$. The element $s i(p)$ sends $x$ to $i(y^p h^{-1})t$.
Consequently $(s i(p))^{-1}qk^{-1}$ conjugates this point to $\ell t$.
Both belong to $(K\cap L)t$, so `LeviDescent` expresses that conjugator
as $i(v')$. This gives $q=s i(pv')k$, the factorization in `Transports`.

## Relative indices and measures

Put $I=K\cap tKt^{-1}$, denoted by `forward`. The group $\theta(J)$
is $K\cap t^{-1}Kt$. Since $\theta(K)=K$, taking the inverse image
under $\theta$ preserves its index in $K$. Conjugation by $t$ then
identifies $\theta(J)$ with $I$ and preserves volume by unimodularity.
The compact open index formula `Haar.relIndex_mul_measure` yields
$[K:I]\mathrm{vol}_G(J)=\mathrm{vol}_G(K)$. The same reasoning in $M$
uses $a$, $V$ and $U$.

To calculate $[K:I]$, write $R=L\vee N$. Factor $\theta(x^{-1})=b\ell n$
for $x\in K$ using the initial filtration level. The lower contraction is
on $\theta^{-1}(b)$, which therefore lies in $I$. Inverting the untwisted
factorization puts $x$ in $(K\cap R)I$. This use of the twist needs no
stability of the opposite subgroup $B$. Thus $[K:I]=[K\cap R:I\cap R]$.

The trace $K\cap R$ splits into the Levi and radical traces because the
opposite component lies in $B\cap R=1$. For $x\in I\cap R$, split
$t^{-1}xt=\ell n$ in $K\cap R$. Upper contraction gives $tnt^{-1}\in K$,
so $t\ell t^{-1}=x(tnt^{-1})^{-1}\in K$ too. Both conjugated factors
belong to $I$, giving the splitting of $I\cap R$. Since $R$ normalizes
$N$ and $L\cap N=1$, `Plancherel.SourceGammaIndexProduct.relIndex_inf_eq_mul`
uses the intermediate group $(I\cap L)(K\cap N)$ to give
$$
 [K:I]=[K\cap L:I\cap L]\,[K\cap N:I\cap N].
$$
Pulling the first factor back by $i$ gives $[V:V\cap aVa^{-1}]$.
This keeps the Levi index even when $h$ moves $V$.

Inside $N$ put $W=K\cap N$ and $Q=I\cap N$. By `chart.restrict`,
$\operatorname{adU}(a)$ acts by $u\mapsto t\theta(u)t^{-1}$. Its inverse
image of $Q$ is $W$ by upper contraction and twist stability. Evaluating
`chart.modulus` at $Q$ gives $\mathrm{vol}_N(W)=r^{-2}\mathrm{vol}_N(Q)$.
The compact open index formula and positivity thus give $[W:Q]=r^{-2}$.
Combining both factors with the volume comparisons yields
$$
 \mathrm{vol}_G(J)\mathrm{vol}_M(V)
   =r^2\mathrm{vol}_G(K)\mathrm{vol}_M(U).
$$
Finally $D_x r=D_y$ by `Corresponds`. Substitution of $c,d$ into this
volume relation gives $D_x c\,\mathrm{vol}_G(J)=D_y d\,\mathrm{vol}_M(U)$,
the last condition of `Transports`.
