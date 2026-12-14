# Extending the field of a twisted Frobenius

Let $A$ be an abelian scheme over a finite field and $u$ a unit in its
endomorphism ring localized at $p$. Write $x$ for Frobenius followed by
$u$ in the rational endomorphism algebra. Assume this algebra is nontrivial
and $x$ has the same rational minimal polynomial as $g$ in a number field
$M$. Put $m=[M:\mathbb Q(g)]$.

`VirtualFiniteFieldActionStatement` gives an abelian scheme $B$ over the
same field with a prime-local unit $w$, a faithful rational action $\rho$
of $M$, and a rational algebra isomorphism from its endomorphism algebra
to the $m$ by $m$ matrices over the rational endomorphism algebra of $A$.
The image $\rho(g)$ is Frobenius followed by $w$, corresponding to the
diagonal matrix with entry $x$.

This is the elementary power construction for adjoining an action, as in
Kottwitz, *Points on some Shimura varieties over finite fields* (1992),
p. 409. It precedes the multiplicity problem of pp. 437–438.
