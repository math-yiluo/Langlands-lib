# Growth of conjugation along polar rays

`Langlands.RealReductive.compactCentralizerLength` proves
`CompactCentralizerLengthStatement`. Write $K$ for the maximal compact
subgroup, $θ$ for the Cartan involution and $σ$ for the Cartan length.
The proof uses the faithful realization $u$ in the ambient real algebra
and its positive symmetric involution trace form $β$.
The qualitative support comparison with Harish-Chandra, *Discrete series for semisimple
Lie groups II* (1966), printed p. 33, is explained on the statement page. The
quantitative argument below is internal.

## A height with exponential growth

Use the continuous height

$$F(g)=1+β(u(g),u(g))+β(u(g^{-1}),u(g^{-1})).$$

Writing $T$ for the regular trace and $d=u(g)-u(θg)$ gives
$F(g)=1+4T(1)+β(d,d)$. Indeed $u(θg)=u(g^{-1})^†$, the involution
preserves the form, and $β(u(g),u(θg))=2T(1)$. Thus the minimum locus is
exactly $K$, and $F\ge 1$.

Take $a=\exp X$ for $X\in\mathfrak p$ and put $g_j=a^{-j}ga^j$.
Conjugation by $u(a)$ is self-adjoint for $β$ since both $u(a)$ and its
inverse are fixed by the algebra involution. Hence
$β(u(g_{j+2}),u(g_j))=β(u(g_{j+1}),u(g_{j+1}))$. Expanding the quadratic
form on $u(g_{j+2})-t u(g_j)$ and on the corresponding difference for
the inverse elements, and adding $(1-t)^2$, gives

$$F(g_{j+2})-2tF(g_{j+1})+t^2F(g_j)\ge 0.$$

Consequently $F(g_1)>tF(g_0)$ for $t>1$ implies inductively
$F(g_{j+1})\ge t F(g_j)$ and $F(g_j)\ge t^j$.

## A uniform first step

Suppose $Z_G(y)\subset K$. For $k\in K$ the element $g=k^{-1}yk$ likewise
has centralizer in $K$ and belongs to $K$. If $a^{-1}ga$ belongs to $K$,
applying $θ$ shows $aga^{-1}=a^{-1}ga$, so $a^2$ centralizes $g$. Then
$a^2\in K$ and $θa=a^{-1}$ imply $a^4=1$. Homogeneity of the length along
polar rays gives $4σ(a)=0$.

For $1\le σ(a)\le 2$ this proves strict growth. The possible $X$ form a
compact set by the norm comparison in `CartanLengthGeometry`. The tube lemma
applied to the strict inequality with variables $(k,X)$ and $(y,t)$ at $t=1$
gives one $t>1$ that works for all these steps, all $k\in K$ and all
parameters $z$ in a neighborhood of $y$.

## Comparing the lengths

For $σ(x)\ge 1$, write $x=k a^n$ with $n=\lfloor σ(x)\rfloor$ by dividing
the polar vector by $n$. Then $1\le σ(a)\le 2$. The preceding estimate gives
$σ(x)\log t\le 2n\log t\le 2\log F(x^{-1}zx)$.

For the reverse comparison of height and length, use the same factorization
for any $g$, taking $n=1$ for $σ(g)<1$. By compactness, choose $M>1$ bounding
the algebra norms of all factors and their inverses, and also $β(v,v)$ on
the unit ball. Submultiplicativity gives $\|u(g^{\pm 1})\|\le M^{n+1}$.
Scaling into the ball yields $F(g)\le 3M^{2n+3}$. Since $n\le 1+σ(g)$ this
gives $\log F(g)\le (\log 3+5\log M)(1+σ(g))$. Combining the bounds and
taking the maximum of the resulting constant and one covers all $x$.

Finally `compactSubgroupConjugate` puts the entire compact centralizer into
$K$ by a fixed conjugation. The product bound `exists_cartanLength_mul_le`
absorbs the fixed translation of the conjugator. The resulting local
estimates give a single bound on a compact family by compact induction,
taking the maximum of two constants at a union.
