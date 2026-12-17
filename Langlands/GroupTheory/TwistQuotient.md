# Torsion coinvariants under a finite quotient

`TwistQuotientStatement` gives the part of Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Proposition 8.2.7 (printed pp. 147–149) that detects whether a character descends. It extracts the relevant consequence of the coinvariant sequence (8.2.9), including the passage to torsion.

Let $\pi:P\to Q$ be a surjection of commutative groups with finite kernel $N$, intertwining automorphisms $s$ and $t$. Write $[p]$ for the image of $p$ in $P_s=P/\{d\,s(d)^{-1}\}$, and similarly for $Q_t$. The induced map
$$
 \rho:(P_s)_{\rm tors}\longrightarrow(Q_t)_{\rm tors},\qquad [p]\longmapsto [\pi(p)]
$$
is surjective, with kernel the classes of elements of $N$. Indeed, an element mapping to a coboundary can be corrected by a lift of that coboundary. Consequently any lift of a torsion class in $Q_t$ has some positive power represented by an element of the finite kernel, so it is itself torsion.

A character into any commutative group therefore factors through $\rho$ precisely when it is trivial on the classes of elements of $N$. The application has $N$ the geometric component group of the special fibre, acting on the possible lifts of a twist.
