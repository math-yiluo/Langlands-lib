# Reduction of the unitary isomorphism statement

`unitaryIsomorphismReduction` proves `UnitaryIsomorphismReductionStatement`
from `HolomorphyReduction`. It derives the holomorphy and bijectivity in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (3) from adjacent
unitary holomorphy, the normalized cocycle, and existence of unnormalized
presentations and pair factors.

Apply `normalized_holomorphic_of_adjacent` to unitarizable blocks and the
condition \(\operatorname{Re}(s_i-s_j)=0\) on inversions. Each inversion of
\(\sigma^{-1}\) pulls back to an inversion of \(\sigma\) in reverse order.
The gap condition thus holds at \(\sigma s\) for the inverse permutation.

Fix a normalized value \(P\) for \(\sigma\) at \(s\), and choose a normalized
value \(Q\) for \(\sigma^{-1}\) at \(\sigma s\). The cocycle identifies
\(Q\circ P\) with the value of the identity presentation, which is bijective.
Apply the same argument starting at \(Q\) to obtain a bijective composite
\(R\circ Q\) for a regular value \(R\) of the inverse of \(\sigma^{-1}\).
The first composite gives injectivity of \(P\). The second gives injectivity
of \(Q\). For any \(x\) in the target of \(P\), surjectivity of \(Q\circ P\)
gives \(y\) with \(Q(P(y))=Q(x)\), and injectivity of \(Q\) gives \(P(y)=x\).
