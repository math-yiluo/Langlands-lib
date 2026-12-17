# Clopen restrictions on powered orbits

For auxiliary tests in the orbital comparison, one can impose conditions on the powered orbit after constructing the local pair. `KPSectionCut` packages a conjugacy-invariant clopen set $S$. Its `linear` operation multiplies the ordinary function by $1_S(x^n)$, and `cover` multiplies the covering function by $1_S(\operatorname{pr}(y))$. The lemmas `linear_ne` and `cover_ne` recover membership and nonvanishing of the original factor. The `detects` lemma preserves detection at $x$ when $x^n\in S$.

`KPSectionFinitePair.cut` proves that the restricted functions still form a finite pair. The power map and projection are continuous, so the indicators preserve local constancy. Support stays inside the original compact support. Scalar multiplication by an $n$th root of unity leaves the power unchanged, and a central coefficient in the cover leaves the projection unchanged. These observations preserve both transformation laws.

In the matching identity the two integrals acquire the same indicator. On the linear side this follows by conjugating the power. On the cover side the coordinate equivalence preserves projection, and the twisted star of $x$ projects to $x^n$. Thus the restrictions preserve the integrands along both orbits or annihilate both, for every allowed quotient measure.

`kpSectionDeterminantCut` specializes to the clopen subgroup where the determinant is an $n$th power. By multiplicativity of the determinant its linear restriction fixes every function (`kpSectionDeterminantCut_linear`). This gives a way to test the determinant on the covering side while retaining the ordinary auxiliary factors.
