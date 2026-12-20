# A compact twisted push from commutators and intertwining

`PolarizedPushStatement` gives a group-theoretic criterion for the
finite pairing in `SplitPhaseStatement`. It is motivated by the two
isotropic directions in Varma, *On descent and the generic packet
conjecture*, Remark 5.27 and Lemma 5.28, pp. 141–143, especially (5.13)
and (5.16). Here the nondegeneracy test is stated in terms of compact
intertwiners.

Take Hausdorff topological groups $G,H$ with Borel Haar measures $\mu,\nu$,
with $\mu$ also right invariant. Assume `IsTwistedPush` and `TwistedFibers`
for $P$ on $G\times V$, with continuous automorphism $\theta$ of $G$, a
homomorphism $\iota:H\to G$ fixed by $\theta$, and density $\delta>0$.
Take compact types $C,c$ on the two groups and a compact open subgroup
$J\subset G$ such that $\iota^{-1}J=K_c\subset V$ and
$\mu(K_C)=\delta\mu(J)$. Let $p:J\twoheadrightarrow R\times S$ be a
surjective homomorphism onto a product of finite groups. Assume
$|R|^2\delta=\tau$.

For $a\in G$ put $x_g=aga^{-1}$ and $q_g=ag\theta(ag)^{-1}$. Require the
following conditions for all $g,h\in J$.

* Conjugation by $ag$ takes $\iota(K_c)$ into $K_C$ and pulls the compact
  character $\eta_C$ back to $\eta_c$.
* The element $q_g$ lies in $K_C$, and $\eta_C(q_g)=1$ if either coordinate
  of $p(g)$ is the identity.
* For $k\in K_C$, whenever $[x_g,[x_h,k]]$ belongs to $K_C$ its value under
  $\eta_C$ is one. Here $[u,v]=uvu^{-1}v^{-1}$.
* If $x_g$ intertwines $C$, meaning the characters agree on the common
  subgroup under conjugation, then the first coordinate of $p(g)$ is one.

Then $d=\sqrt{\tau}/\sqrt{\delta}$ is positive and there is a
Schwartz–Bruhat test $v$ on $G$ with

$$d\int_G v\,d\mu=1,\qquad P(v,c.f)(y)=C.f(ay\theta(a)^{-1}).$$

Applying this criterion to a lattice still requires the product quotient,
the character and intertwining checks, and the index formula.
