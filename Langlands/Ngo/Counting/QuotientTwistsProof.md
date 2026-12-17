# The equivalence from quotient torsors to Frobenius twists

`quotientTwists` proves `QuotientTwistsStatement` by combining torsor descent,
realization and the continuous cocycle description of `SchemeTwists`. Write
$\sigma$ for geometric Frobenius. We use left actions throughout.

## Sections and labels

`schemeCocycle` supplies smoothness of the discrete module of geometric
group points, a continuous cocycle $z(t)$ for every twist $t$, and the invariant
weight $t\mapsto [z(t)]$. For a quotient object $A=(P,a)$ and a geometric
section $x$, write $z_x(g)$ for the element carrying $g(x)$ to $x$.
`torsorDescent` gives the twisted point
$$
T(A,x)=(a(x),z_x(\sigma))
$$
and a continuous cocycle with values $z_x(g)$. Uniqueness at $\sigma$ identifies
this cocycle with $z(T(A,x))$.

For $f:A\to B$ and sections $x,y$, the label $h$ is defined by $h f(x)=y$.
The arrow bijection in `torsorRealization` gives the point equation
and the change of cocycle formula. Evaluating the latter at $\sigma$ makes
$h$ an arrow from $T(A,x)$ to $T(B,y)$. Choose one section $s_A$ per object
using torsor descent. This gives a functor $F(A)=T(A,s_A)$, since the label
of the identity with the same section is $1$ and the label of a composite
$f'\circ f$ is $h'h$. Indeed, equivariance gives
$h'h f'(f(x))=h'f'(y)$, and simple transitivity determines the label.

## Equivalence and weight

Injectivity of the label bijection gives faithfulness. For fullness, let $h$
label an arrow $F(A)\to F(B)$. It carries the first point to the second.
The arrow formula for $z$ and the identification above give
$$
z_{s_B}(g)=h z_{s_A}(g) g(h)^{-1}
$$
for every Galois element $g$. The label bijection therefore supplies a
quotient arrow mapping to the given arrow.

For each $t=(m,p)$, the cocycle $z(t)$ satisfies $z(t)(g)g(m)=m$ for all $g$.
Realization gives $A,x$ with $T(A,x)=t$, since $z(t)(\sigma)=p$. The identity
of $A$, labelled using $s_A$ at the source and $x$ at the target, gives an
isomorphism $F(A)\simeq T(A,x)$. This proves essential surjectivity, and
`Functor.asEquivalence` gives the required equivalence.

Finally `Weight.pullback` along $F$ gives the continuous $H^1$ weight. For
any section $x$ the same change of section along the identity equates its
value at $A$ with $[z(T(A,x))]=[z_x]$ by invariance.
