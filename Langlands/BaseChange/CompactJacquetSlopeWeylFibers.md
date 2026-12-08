# Weyl fibers on an ordered slope chamber

Let \(F\) be a nonarchimedean local field, \(B\) an ordered block shape
and \(T\) a rational maximal torus of \(\mathrm{GL}_n(F)\) contained in
the block Levi \(M\) of \(B\). The map `compactJacquetSlopeOrbitMap`
sends \((Tx,t)\) to \(x^{-1}tx\), with \(t\) ranging over the ambient
regular points of \(T\) in the slope chamber for \(B\).
`CompactJacquetSlopeWeylFibersStatement` asserts that every nonempty
fiber has cardinality \(|N_M(T)/T|\), which is finite and positive.

The inclusion of the Levi normalizer into the ambient normalizer induces
an injection on cosets modulo \(T\). The ambient Weyl fiber over
\(x^{-1}tx\) is indexed by \(N_{\mathrm{GL}_n(F)}(T)/T\). The point of
the fiber indexed by a coset with representative \(k\) has torus
coordinate \(k^{-1}tk\). If this coordinate belongs to the chamber,
`compactJacquetSlopeConjugacy` forces \(k\) into the Levi. Conversely,
conjugation by the Levi preserves the chamber. This identifies the
restricted fiber with the Levi normalizer quotient. Finiteness follows
from the injection into the finite ambient quotient, and the identity
coset gives positivity.

This count uses the conjugacy geometry of the regular contracting region
\(P_m=P\) in Laurent Clozel, *The fundamental lemma for stable base
change*, Duke Mathematical Journal 61 (1990), §2.1, pp. 259–262.
