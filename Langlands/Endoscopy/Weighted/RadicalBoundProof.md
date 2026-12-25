# Proof of the compact bounds for twisted conjugation along a contracting radical

`Langlands.Endoscopy.Weighted.Unramified.radicalBound` proves
[`RadicalBoundStatement`](RadicalBound.md), the conjunction of
`DisplacementBoundStatement`, proved by `displacementBound`, and
`ConjugationBoundStatement`, proved by `conjugationBound`. The statement,
its conventions and its origin in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.2, pp. 185–186 and II.4.5,
pp. 304–305, are described on the page of the statement. The Lean proof
carries out the contraction argument sketched there.

## Notation

$G$ is a locally compact Hausdorff group and $B$ a topological twisted
space on $X$. We are given $\iota\colon Y\to X$, a closed subgroup $N$, an
element $t\in G$ and a continuous map $\pi\colon Y\to C$ to a Hausdorff
space, with `ContractingRadical B ι N t` and `IsolatedRadical B ι N π c`.
Write $\sigma^r(n)=t^rnt^{-r}$, $G_{\iota(y)}$ for the stabilizer
`B.centralizer (ι y)`, and
$$
  d_y(n)=n^{-1}\operatorname{Ad}(\iota(y))(n)
$$
for the displacement, where $\operatorname{Ad}$ is `TwistedSpace.ad`.

## Algebraic lemmas

The namespace `RadicalBound` contains four lemmas.

- `conj_eq_left_displacement`: $n^{-1}\delta n=d(n)\,\delta$, that is
  `B.conj n δ = B.left (n⁻¹ * B.ad δ n) δ`. It follows from the definition
  of `TwistedSpace.conj`, the commutation of the two actions and
  `TwistedSpace.right_eq_left_ad` ($\delta g=\operatorname{Ad}(\delta)(g)\,\delta$).
- `mem_centralizer_iff_displacement`: $n$ stabilizes $\delta$ exactly when
  its displacement is $1$, by `TwistedSpace.mem_centralizer_iff_ad_eq`.
- `displacement_conj_pow`: if $t$ stabilizes $\delta$ then
  $\operatorname{Ad}(\delta)(t)=t$, so the automorphism
  $\operatorname{Ad}(\delta)$ commutes with $\sigma^r$ and
  $d(\sigma^r(n))=\sigma^r(d(n))$.
- `conj_pow_mem`: if $tnt^{-1}\in N$ for all $n\in N$
  (`ContractingRadical.normalizes`), then $\sigma^r(N)\subseteq N$ for all
  $r$, by induction on $r$.

## Continuity of the displacement

The chart $\Phi(y,n)=n\,\iota(y)$ of `ContractingRadical.chart` is a closed
embedding $Y\times N\to X$. Its restriction to $n=1$ shows that $\iota$ is
continuous. By `ContractingRadical.stable`, $d_y(n)\in N$ for $n\in N$, and
$$
  \Phi(y,d_y(n))=n^{-1}\iota(y)\,n
$$
is continuous in $(y,n)$ because both actions are continuous. As $\Phi$ is
an embedding, $(y,n)\mapsto(y,d_y(n))$ is continuous from $Y\times N$ to
itself, and so is the displacement $d\colon Y\times N\to N$.

## The displacement bound

Let $L\subseteq Y$ and $T\subseteq G$ be compact. Choose a compact
neighbourhood $W$ of $1$ in $G$, so that $1\in\operatorname{int}W$, and put
$$
  K=W\cap N\cap\{m\in G : t^{-1}mt\notin\operatorname{int}W\}.
$$
It is compact, being the intersection of $W$ with a closed set, and it
does not contain $1$.

*The annulus misses the class.* Suppose $m\in K$, $\pi(y)=c$ and
$d_y(m)=1$. Then $m\in G_{\iota(y)}$. `IsolatedRadical` at $y$ gives a
neighbourhood $V$ of $1$ in which every element of $N\cap G_{\iota(y)}$
equals $1$. `ContractingRadical.contracts`, applied to the compact set
$\{m\}$, gives $r$ with $\sigma^r(m)\in V$. Since $t\in G_{\iota(y)}$
(`ContractingRadical.fixed`) and $\sigma^r$ preserves $N$, the element
$\sigma^r(m)$ lies in $N\cap G_{\iota(y)}$. Hence $\sigma^r(m)=1$ and
$m=1$, which contradicts $1\notin K$.

*A neighbourhood of the class.* Since $K\subseteq N$ and $N$ is closed,
$L\times K$ is a compact subset of $Y\times N$, so its image under $(y,m)\mapsto(\pi(y),d_y(m))$ is compact
and therefore closed in the Hausdorff space $C\times G$. By the previous
step it misses $(c,1)$, so its complement contains a product
$U_0\times V_0$ of neighbourhoods of $c$ and of $1$. Thus $y\in L$,
$\pi(y)\in U_0$ and $m\in K$ imply $d_y(m)\notin V_0$.

*Uniform contraction.* The set $T\cap N$ is a compact subset of $N$, so
`ContractingRadical.contracts` gives $R$ with
$\sigma^r(T\cap N)\subseteq V_0$ for all $r\ge R$.

*The first entry.* Put
$$
  A=\bigcup_{r=0}^{R}t^{-r}\,W\,t^{r},
$$
a finite union of compact sets. Let $y\in L$ with $\pi(y)\in U_0$, and
$n\in N$ with $d_y(n)\in T$. It suffices to find $r\le R$ with
$\sigma^r(n)\in W$. Suppose there is none. Applied to $\{n\}$, the
contraction gives some $r$ with $\sigma^r(n)\in W$; let $r_0$ be the least
one (`Nat.find`). Then $r_0>R\ge 0$, so $r_0=k+1$ with $\sigma^k(n)\notin W$.
Hence $m=\sigma^{r_0}(n)$ lies in $W\cap N$ and
$t^{-1}mt=\sigma^k(n)\notin\operatorname{int}W$, that is, $m\in K$. On the
other hand $d_y(n)\in T\cap N$, so
$d_y(m)=\sigma^{r_0}(d_y(n))\in V_0$ because $r_0\ge R$. This contradicts
the choice of $U_0\times V_0$.

So $U_0$ and $A$ satisfy `DisplacementBoundStatement`.

## The conjugation bound

Let $T\subseteq X$ be compact. Since $\Phi$ is a closed embedding,
$P=\Phi^{-1}(T)$ is compact (`IsClosedEmbedding.isCompact_preimage`), and
so are its projection $L$ to $Y$ and its image $T'$ under
$(y,n)\mapsto n$ in $G$. The displacement bound for $L$ and $T'$ gives a
neighbourhood $U$ of $c$ and a compact set $A$. If $\pi(y)\in U$, $n\in N$
and $n^{-1}\iota(y)n\in T$, then `conj_eq_left_displacement` gives
$\Phi(y,d_y(n))\in T$, that is, $(y,d_y(n))\in P$. Hence $y\in L$ and
$d_y(n)\in T'$, and the displacement bound gives $n\in A$.

The proof uses neither the Hausdorff property of $X$ nor the openness of
the orbit maps in `TwistedSpace.IsTopological`.
