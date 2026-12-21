# Compact twisted descent in a split chart

`ChartPushStatement` gives the compact tensor identity used in
`TwistedIsolationStatement`, with the twist invariance used for compact
traces. It combines the lattice calculation of `LatticeQuotientStatement`,
the character estimates of `ChartCommutatorStatement`, and the factored
criterion of `FactoredPushStatement`. The model is Varma, *On descent and
the generic packet conjecture*, Remarks 5.25–5.26 and Lemma 5.28,
pp. 141–143, especially (5.11) and (5.16)–(5.17).

Use the nonarchimedean field $F$ of characteristic zero, spaces $X,Y,T$,
ambient group $G$ and compact open additive subgroups $A,B,Z$ as in
`LatticeQuotientStatement`. Write $L=(A\times B)\times Z$,
$D(p,z)=(2p,z)$ and $\dim Y=\dim X+d$. Put

$$m=|2|_F,\qquad \delta=m^{\dim(X\times Y)},\qquad
r=\frac{\sqrt{m^d}}{\sqrt{\delta}},$$

where the absolute value uses the additive Haar scaling character. The
scalars $t_n\in F^\times$ tend to zero. Assume the following data.

* The Borel Haar measure on $G$ is also right invariant. Let $H$ be a
  Hausdorff topological group with Borel Haar measure, $V$ a neighborhood
  of its identity, $\theta$ a continuous involutive automorphism of $G$
  and $\iota:H\to G$ an injective homomorphism fixed by $\theta$. The
  tensor map $P$ satisfies `IsTwistedPush` and `TwistedFibers` with density
  $\delta$ for these data.
* The chart $e$ satisfies `ChartAddition`, and locally at zero
  $\theta e(p,z)=e(-p,z)$. A chart $f$ for $H$ contains zero in its
  source and satisfies $\iota f(z)=e(0,z)$ near zero. A monoid map
  $\rho:G\to N$ to a normed ring satisfies
  $\rho(e(v))-1=O(\|v\|)$ near zero. Fix $b>0$.
* Two subgroups $U,Q$ of $G$ are preserved by $\theta$, as is a
  character $\chi$ of $U$.

For all sufficiently large $n$, take any fixed point $a$ of $\theta$ and
compact types $C,c$ on $G,H$. Write $x=\mathrm{Ad}(a)$,
$J=e(t_nL)$ and $K=e(t_nD(L))$. Require the following.

1. The groups of the types are $K_C=x(K)$ and $K_c=f(t_n Z)$.
   The type $C$ factors along $U,Q$ with character $\chi$ on $U$ and
   trivial character on $Q$ in the sense of `CompactType.Factored`.
2. The images under $x\circ e$ of the scaled $A$ and $B$ axes lie in
   $U$ and $Q$, respectively. Every element of $x(J)\cap U$ intertwining
   $C$ belongs to $K_C$.
3. For $k\in K_C$, the bound
   $\|\rho(x^{-1}(k))-1\|\le b\|t_n\|^2$ implies $\eta_C(k)=1$.
   For $j\in K_c$ and $k\in K_C$ with $k=x(\iota j)$ assume
   $\eta_C(k)=\eta_c(j)$.

Then $C$ is invariant under $\theta$, $r>0$, and some Schwartz–Bruhat
function $v$ on $G$ satisfies

$$r\int_G v\,d\mu=1,\qquad P(v,c.f)(y)=C.f(ay\theta(a)^{-1}).$$

The bound on $n$ precedes $a,C,c$. The criterion does not construct the
compact types or assert the conductor and intertwining hypotheses for a
particular representation.
