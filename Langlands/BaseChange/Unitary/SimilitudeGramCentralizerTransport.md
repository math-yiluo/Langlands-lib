# Centralizer transport by an algebra conjugator

`SimilitudeGramCentralizerTransport` concerns an algebra with involution over a
commutative ring. Let $i$ identify a group $X$ with the fixed subgroup of an
endomorphism $\theta$ of the similitude group. Assume $\theta^l=1$ and that
$\theta$ acts on the unit and multiplier coordinates by group endomorphisms
$T$ and $S$. Write $u$ and $m$ for these two projections.

Take $x\in X$ and a similitude $y$. Assume that the algebra units centralizing
$a=u(i(x))$ commute with each other. Suppose the ordered norm $n$ of $y$ has
$u(n)=W^{-1}aW$ and $m(n)=m(i(x))$ for some algebra unit $W$. Then the ordinary
centralizer of $x$ in $X$ is isomorphic to the twisted centralizer of $y$.
The image of $p$ has unit $W^{-1}u(i(p))W$ and multiplier $m(i(p))$.

This algebraic statement derives from the centralizing Gram criterion
`SimilitudeTorus.exists_gram_conjugate` and rotation of the ordered norm.
The Gram criterion makes conjugation preserve the similitude relation on the
centralizer. Rotation puts $W u(y) T(W)^{-1}$ in the commutative centralizer
of $a$, which converts fixed points into twisted centralizers.
