# The dual cocycle and the character of the quotient

`DescentCharacterStatement` isolates the calculation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.8(1)–(3), pp. 894–895, for the signed relations of
VII.7.6, pp. 881–882.

## Dual comparison

Use a topological group $\Gamma$ modelling the Weil group. A two-term
`CoeffComplex` $D$ models the map between the dual tori in (3), with
actions $\beta,\gamma$ on $B,C$ and differential $g:B\to C$. Write $s$
for MW's lift $\bar s_{\rm sc}$. The injection $j:B\to H$ models the
inclusion into the ambient simply connected dual group. The action on
$H$ represents the endoscopic action, while $\beta$ represents the torus
action. Assume the following relations.

* The preimage of the centre of $H$ is killed by $g$ and
  $\sigma\mapsto\beta_\sigma(s)$ is locally constant.
* The action on the torus differs from that on $H$ by conjugation
  by $m_\sigma$ centralizing $j(s)$. The element
  $j(s)\sigma(j(s))^{-1}$ is central.

Then $g(s)$ is invariant. There are total cocycles $z,t$ with the
same class and respective pairs $(a,1)$ and $(1,g(s))$, suppressing
the trivial degree $-2$ term. Here
$$
 a(\sigma)=s/\beta_\sigma(s),\qquad
 j(a(\sigma))=j(s)\sigma(j(s))^{-1}.
$$
Only locally constant cocycles are used in this comparison.

## Descent

Let $A$ model the adelic abelianization of the adjoint group on p. 895
and $G$ the ambient adelic point group. Supply maps $p:A\to Q_1$ and
$q:G\to Q_2$, and an assignment `pair` of characters of $A$ to
classes in $D.H0$. In these terms $\omega_H$ is the character paired
with $[z]$. Assume the pullback of the continuous character $\omega_1$
along $p$ is the character paired with $[t]$, and the pullback of
$\omega_2$ along $q$ is $\omega$.

The maps from $Q_{1,2}$ to the first two factors pass through $A$ and
$G$ via $i,i'$ with $\omega_H i=\omega i'$. The first map from
$Q_{1,3}$ passes through $A$ via $k$ with $\omega_H k=1$. For the
map from $Q_{2,3}$ to $Q_2$ assume representatives $k'$ in $G$ with
$\omega k'=1$. These representatives can be chosen pointwise.
The factorizations, duality input and these consequences of agreement
and unramifiedness are hypotheses.

The conclusion gives $\omega_1 p=\omega_H$, agreement of the three
characters $\omega_1,\omega_2,1$ on all pairwise groups, and a unique
continuous character $\eta$ on $Q_\infty$ satisfying
$$
 \eta(\operatorname{project}(x_1,x_2,x_3))=
 \omega_1(x_1)\omega_2(x_2).
$$
