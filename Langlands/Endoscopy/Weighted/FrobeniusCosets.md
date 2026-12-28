# Twisted fixed points on cosets

Let $J,R,D,F,\partial$ be as in `FrobeniusCentralizer`. The data `Cosets`
are a group $G$ with endomorphism also denoted by $F$, an equivariant
embedding $\iota:J\to G$, and a subgroup $K$ fixed pointwise by $F$.

For $x=gK$ write `Fix` for $\iota(a)F(g)=g$. This is independent of the
representative by cancellation of $k=F(k)$ on the right, and determines
$a$ uniquely by injectivity. Translating $x$ by $\iota(t)$ multiplies $a$
by $\partial t$. In particular a stabilizer element of a solution is fixed
by $F$.

For a chosen twist $j\in J$, `Solves` requires `Fix` with $a\in Rj$ and
`Matches` requires `Fix` with $a/j\in R\partial J$. By `matches_iff`,
matching is equivalent to the existence of a translate by an element of
$D$ solving the twisted equation. Indeed $D\ker\partial=J$ permits writing
$a/j=r\partial d$ with $d\in D$ and $r\in R$, and one translates by
$d^{-1}$. The converse uses the same translation formula. For an existing
solution, `solves_translate_iff` shows that the translating elements
preserving the solution condition are exactly $\partial^{-1}R$.

Finally, let $L\supseteq K$ have fixed subgroup $K$ and suppose that for
each $u\in L$ there is $k\in L$ with $uF(k)=k$. If
$\iota(a)F(g)L=gL$, take $u=g^{-1}\iota(a)F(g)$. Then $gk$ is an exact
solution, and the ratio $y^{-1}gk$ for another solution $y$ above $gL$
is in $L$ and fixed, hence in $K$. This proves `existsUnique_exact`.
The argument is an elementary reduction of the fixed point equation
conditional on Lang surjectivity on $L$.
