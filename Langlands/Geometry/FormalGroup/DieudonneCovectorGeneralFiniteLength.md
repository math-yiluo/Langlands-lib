# Finite length of primitive covectors

Let \(k\) be a perfect field of characteristic \(p\) and \(G\) a finite
commutative group scheme over \(k\) killed by a power of \(p\).
`finiteLength_of_finitePTorsion_groupScheme` proves that its primitive
covectors have finite length over \(W(k)\). Jean-Marc Fontaine,
*Groupes p-divisibles sur les corps locaux*, Astérisque 47–48 (1977),
Chapter III, computes the length in the étale case in Proposition
3.4(i), pp. 141–142, and in the connected case in Proposition 4.5(i),
p. 150. The argument here treats general \(G\) directly by the
nilradical filtration and proves finiteness without computing the length.

Write \(A\) for the coordinate algebra and \(N\) for its nilradical.
The bialgebra argument applies whenever the primitive module \(M\) is
killed by \(p^r\). For \(G\) this follows by additive pullback. In
`nilFiltration`, the submodule \(K_n\) is the kernel of reduction to
full covectors over \(A/N^{n+1}\). The coordinate recursion and the
multiplicativity of coordinate Verschiebung show that the zeroth
coordinate alone detects membership in \(K_n\).

For \(x\in K_n\), reduction modulo \(N^{n+2}\) puts all entries in
the square-zero ideal \(N^{n+1}/N^{n+2}\). Thus the zeroth coordinate
modulo \(N^{n+2}\) is linear over \(W(k)\) with target action through
the constant coefficient. Its kernel lies in \(K_{n+1}\) and its
image has finite length by finite dimensionality over \(k\). Since
\(N\) is nilpotent, descending induction gives finite length of \(K_0\).

In the reduced quotient, Frobenius is injective on full covectors,
so \(FV=p\) puts the image of \(M\) in the kernel of \(V^r\). The
kernel of \(V\) consists of single-entry covectors and has finite
length. The semilinear kernel filtration gives the same conclusion for
\(V^r\). Combining this with the result for \(K_0\) proves the claim.
