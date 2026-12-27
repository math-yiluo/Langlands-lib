# Counting unit orbits modulo the covering image

This is an index calculation for the covering chart of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146. Let \(j:H\to G\) be the covering map on points, \(q:G\to A\) a homomorphism with kernel \(j(H)\), and \(J=j^{-1}(K)\) for open subgroups \(K,J\). For a subgroup \(T\) and \(a\in G\), `projectedLevel` is
\[
E=q(K\cap a^{-1}Ta).
\]

`UnitPieces.piece_eq` shows that the \(J\)-orbits of \(Tak\) and \(Tal\), for \(k,l\in K\), coincide precisely when \(q(kl^{-1})\in E\). An equality \(Talj(h)=Tak\) gives the representative \(k(lj(h))^{-1}\) of that image. Conversely, for a representative \(b\) of the image, \(l^{-1}b^{-1}k\) lies in the kernel and lifts to \(J\). Thus the two orbits intersect and are equal.

`UnitPieces.card_projected` identifies the count of distinct orbits with \([q(K):E]\). The map from \(K\) uses inverse representatives to agree with the left coset convention for subgroup indices. It descends to a bijection from the quotient by \(K\cap q^{-1}(E)\), and the relative index formula for a preimage gives the result. The identity uses `Nat.card`, so it does not require finiteness of the ambient quotient.
