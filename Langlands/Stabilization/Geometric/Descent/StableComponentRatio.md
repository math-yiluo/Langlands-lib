# Central translations and the stable component index

James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`),
§2, p. 27 after (2.11), identifies the stabilizer of a lift in the stable
expansion with the rational points of a component group. This is the source
of the denominator in Corollary 2.2(b), (2.9).

`StableComponentRatioStatement` isolates the algebraic calculation over
any characteristic-zero field $F$. Let $q:G\to Q$ be a central quotient
of connected reductive groups by an induced torus $i:Z\hookrightarrow G$.
Take $x\in G(F)$ with **connected** full centralizer, set $y=q(x)$,
and write $D=C_Q(y)$, $P=D/D^\circ$ for the full centralizer and its
fppf component quotient. Write $L=\overline F$. The assertion is an
isomorphism

$$
 e:P(F)\simeq \{z\in Z(F)\mid i(z)x\text{ is conjugate to }x\text{ in }G(L)\}.
$$

It specifies the isomorphism by the formula
$i(e(d))=g^{-1}xgx^{-1}$ over $L$ for **every** lift $c\in D(L)$ of
$d\in P(F)$ and every $g\in G(L)$ with $q(g)=c$. In particular it does
not require $d$ to admit a rational lift. The image of
$D(F)/D^\circ(F)$ in $P(F)$ corresponds exactly to those $z$ for which
the conjugacy holds in $G(F)$. The order equality is included explicitly.

The formulation is derived by considering the commutator sequence of
`RationalComponentRatioStatement` over the algebraic closure. There the
upstairs component group is trivial by connectedness and every component
has a representative. The formula is Galois equivariant, so passing to
fixed points gives the displayed groups. The assertion about the image of
rational representatives uses the rational commutator sequence over $F$.
This explains both the connectedness premise and the use of geometric
lifts. In the application with connected centralizer upstairs the cocycle
of any geometric conjugator already lies in the neutral centralizer, as
required for stable conjugacy. Restrictions at places outside a finite
set and the comparison of distribution measures are separate from this
algebraic assertion. This module states the result without proving it.
