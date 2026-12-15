# Proof of transport in Gram coordinates

`similitudeGramCentralizerTransport` uses the two coordinates of a similitude.
The multiplier group is abelian, so the unit coordinate detects commutation.
Write $a=u(i(x))$ and let $n$ be the ordered norm of $y$.

By `SimilitudeTorus.exists_gram_conjugate`, the left Gram of $W$ centralizes
$a$. Thus it commutes with the unit of each similitude centralizing $i(x)$.
`conjugateByWithGram` conjugates these units by $W$ with the multiplier unchanged.
The resulting similitudes centralize $n$.

The rotation formula gives $u(y)^{-1}u(n)u(y)=T(u(n))$. Applying
`commute_of_norm_conjugator` to $W$ and $T(W)$ shows that
$W u(y) T(W)^{-1}$ centralizes $a$. Hence it commutes with each centralizing
unit $b$. For $z=W^{-1}bW$, cancelling the outer factors now gives
$u(y) T(z)=z u(y)$ exactly when $T(b)=b$. On multipliers the twisted equation
immediately reduces to fixedness. This proves that the construction sends
centralizing points from $X$ into the twisted centralizer. The coordinate
formulas give multiplicativity and injectivity.

Every twisted centralizer element centralizes the ordered norm. Transport
commutativity of the algebra unit centralizer by conjugation and apply the
same Gram argument with $W^{-1}$. The resulting preimage is fixed by the
equivalence of equations just established, so it comes from $X$. Injectivity
of $i$ detects its commutation with $x$, proving surjectivity.
