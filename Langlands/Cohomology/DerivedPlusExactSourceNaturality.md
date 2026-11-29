# Naturality in the exact source functor

A natural transformation \(\rho\colon T\to U\) between additive exact functors of abelian categories gives `mapDerivedPlusNatTrans` on the bounded-below derived categories. This lifts Mathlib's transformation for ordinary derived categories using the full inclusion. Its formula on localization representatives uses the termwise map, and its formula on single complexes uses the original coefficient map.

For additive functors \(F\colon C\to B\), \(G\colon D\to B\) and a comparison \(F\to G\circ T\), the right-derived map composed with the derived change from \(T\) to \(U\) equals the comparison induced by \(F\to G\circ T\to G\circ U\). This uses enough injectives in \(C,D\), the universal property of right derivation, and naturality of the right-derived unit on bounded-below complex representatives. The same equality on degree-zero coefficients follows using the single-complex formula.
