# Specializing a relative group homomorphism

For a morphism $q:T\to S$ and a homomorphism $m:q^*M\to N$ on $T$,
`parameterMap` specializes $m$ at $x:U\to T$ as a homomorphism
$(qx)^*M\to x^*N$. This is the operation used in Ngô §3.11, p. 54,
to pass from endoscopic transfer to the homomorphism on a given disc.

`parameterMap_natural` compares the specialization at $x$ pulled back
along $a:V\to U$ with specialization at $xa$. The proof uses naturality
of pullback comparison for $m$ and associativity for the three pullbacks
of $M$. In particular `parameterMap_isIso_iff` compares invertibility,
and `DiscMapExtension.ofParameter` gives the corresponding square over
a coefficient extension of discs. `DiscMapExtension.transport` composes
this square with a change of group coordinates.

`DiscMapExtension.generic_iff` identifies the two generic isomorphism
conditions. The two ways of restricting to $L((t))$ agree on coefficients.
The naturality of iterated pullback compares the two homomorphisms there,
and faithful flatness of $K((t))\to L((t))$ reflects isomorphisms.

