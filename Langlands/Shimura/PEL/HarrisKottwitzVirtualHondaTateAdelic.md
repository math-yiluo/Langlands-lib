# Assembling local regular field modules away from one prime

Let $F$ denote the prime-to-$p$ finite adeles of the rationals. A number
field $M$ acts $F$-linearly on a module $V$ isomorphic over $F$ to
$F\otimes_{\mathbb Q}M$. Suppose that at every retained place there is a
surjective rational linear map from $V$ to $\mathbb Q_\ell\otimes_{\mathbb Q}M$
respecting evaluation of scalars and the action of $M$ by multiplication.
`VirtualAdelicFieldStatement` asks for a single $F$-linear isomorphism to
$V$ intertwining the regular action of $M$ with the given one.

This is the assembly step for the unpolarized Tate comparison of a single
virtual factor. Its basis is regular adelic conjugacy applied to the
multiplication operator of a primitive element, whose characteristic
polynomial is separable. The passage to the retained places is the one
in `VirtualAway.isConj_of_adelic`.
