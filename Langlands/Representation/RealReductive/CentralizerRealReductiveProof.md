# The real reductive centralizer and the parabolic product

The theorem `Langlands.RealReductive.centralizerRealReductive` proves
`CentralizerRealReductiveStatement`. It gives the polynomial hull conditions
for \(Z=Z_G(A)\) and its zero group \(M\), and a multiplication homeomorphism
from \(M\times A\times N\) to the closed product \(P_A=ZN\). The construction
corresponds to Wallach, *Real Reductive Groups I* (1988), §§2.2.4 and 2.2.6–2.2.7,
printed pp. 49–51. Wallach writes \(M_F\) for \(Z\) and \({}^0M_F\) for \(M\).

`CentralizerHullProof` proves the hull conditions by realizing \(Z\) through
linear commutator equations, then applying the split-component weight theory
to that realization. The same module recovers the \(A\)-factor of \(z\in Z\)
from character logarithms and gives the multiplication homeomorphism
\(M\times A\to Z\).

`ParabolicNilradicalContraction` identifies \(N\) with the subgroup contracted by inverse
powers of \(q=\exp H_0\). The unit image of \(Z\) commutes with \(q\), so it
normalizes that contracting subgroup. Pulling back gives the normalization
of \(N\) by \(Z\) and identifies \(Z\vee N\) with the product set \(ZN\).
Its membership test is the preimage of `P.parabolicUnits`, the closed product
in the unit realization.

For containment in the parabolic normalizer, a vector of \(\mathfrak g\)
belongs to \(\mathfrak p=\mathfrak g_0+\mathfrak n\) if and only if its
conjugates under \(q^{-m}\) converge to a vector \(Y\in\mathfrak g_0\).
Indeed, \(q\) fixes \(Y\) and the difference contracts to zero. Conjugation
by \(z\in Z\) commutes with these powers and preserves the zero root space.
For \(n\in N\), conjugating \(\operatorname{Ad}(n)X\) by \(q^{-m}\) gives the
conjugate of \(q^{-m}Xq^m\) by \(q^{-m}nq^m\), which converges to the same limit
as \(q^{-m}Xq^m\). Applying these preservation results to the inverses shows
that both \(Z\) and \(N\) normalize \(\mathfrak p\).

Uniqueness of the unit factorization gives a bijection \(Z\times N\to P_A\).
The inverse has continuous \(Z\)-coordinate by `ParabolicPair.continuous_leviPartUnit`
and the embedding into the units. Its \(N\)-coordinate is \(z^{-1}g\) for
\(g\in P_A\), so it is continuous as well. Composing with \(M\times A\to Z\)
and reassociating the product yields the stated forward map
\((m,a,n)\mapsto (ma)n\).
