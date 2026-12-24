# A torus above an arbitrary maximal torus

`GeometricPreimageStatement` gives the geometric input for the maximal-torus
lift in the coordinates of Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, Lemma 2.3.2 and Construction 2.7.1,
pp. 21 and 37–38. The construction there takes the inverse image of a
maximal torus in a central extension. Here we use the particular extension
arising from the semidirect product. This geometric step works over any
field and does not require that the kernel torus be induced.

Let $G$ be connected reductive. Fix a maximal torus $j:T\to G$ and the
simply connected derived cover $p:C\to G$ with preimage torus $U$ and
projections $l:U\to C$ and $d:U\to T$. There is an algebraic action $A$
of $T$ on $C$ by automorphisms satisfying `IsGeometricConjugation`. On
points over every test scheme the three laws are

$$p(A(t)c)=j(t)p(c)j(t)^{-1},\qquad A(t)l(u)=l(u),\qquad
 A(d(u))c=l(u)c l(u)^{-1}.$$

For each further choice with maximal torus $b:S\to G$, there is a torus
$R$ with data `GeometricPreimage`. It is the scheme pullback of $b$ along
$(c,t)\mapsto p(c)j(t)$, with maps $r:R\to S$ and $(y,t):R\to C\times T$.
Here $r,t$ are homomorphisms, and

$$y(xz)=y(x) A(t(x))y(z)$$

on all test schemes. Thus the map $(y,t)$ respects the group law of
$C\rtimes T$. The homomorphism $i:U\to R$ has $yi(u)=l(u)^{-1}$,
$ti=d$ and $ri=1$. This orientation agrees with `PreimageTorus` in
`Langlands.Endoscopy.Cover.MaximalTorus`.
