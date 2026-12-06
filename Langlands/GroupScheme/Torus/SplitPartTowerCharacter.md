# Character restriction to an intermediate largest split torus

Let \(K/k\) be normal, \(E/K\) be Galois, and \(T\) be an affine commutative
group scheme over \(k\) that is a split torus over \(E\). If \(S\) is a
largest split subtorus of \(T_K\), equality of two characters of \(T_E\) on
\(S_E\) is preserved by coefficient conjugation over \(k\). The morphism
`torusTowerMap` uses the canonical comparison from the iterated pullback of
\(T\) to \(T_E\).

The proof identifies the image of \(X_*(S_E)\) with the cocharacters of
\(T_E\) fixed by \(\operatorname{Aut}_K(E)\). A fixed cocharacter descends
to \(K\) and factors through \(S\) by the defining property of the largest
split subtorus applied to \(\mathbb G_m\). In the other direction,
splitness of \(S\) gives descent of every cocharacter of \(S_E\). Because
\(K/k\) is normal, conjugating an automorphism over \(K\) by an automorphism
over \(k\) again gives an automorphism over \(K\). The character and
cocharacter actions preserve their pairing, and the pairing for the split
torus \(S_E\) separates characters. This proves the asserted equality
after conjugation.
