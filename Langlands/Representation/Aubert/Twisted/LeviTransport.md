# Transport in Levi coordinates

Let \(Q=M N\) be a semidirect decomposition with closed radical \(N\),
and \(b:B\to M\) a continuous group isomorphism with continuous inverse.
`LeviCompatibility` requires the ambient automorphism \(\theta\) to
preserve \(Q,N\) and satisfy \(\theta b=b\sigma\) for an automorphism
\(\sigma\) of \(B\). Surjectivity of the chart and invertibility of the
automorphisms imply preservation of \(M\) in both directions.

`Transport.hom` writes an intertwiner over an automorphism as a morphism
to the pullback. `LeviCompatibility.restrict` applies normalized Jacquet
restriction to this morphism and then the inverse of the Jacquet transport
isomorphism in `General.GroupTransport`. The result in \(B\)-coordinates
acts on coinvariant classes by \([v]\mapsto [Tv]\).

`LeviCompatibility.induce` first interprets the coefficient map in
\(M\)-coordinates using the inverse chart. It then applies normalized
induction and the inverse induction transport isomorphism. On sections
the resulting formula is \(f\mapsto (g\mapsto T(f(\theta^{-1}g)))\).
Both computations follow by evaluating the specified maps. These internal
constructions retain the normalizations used in the face comparison for
AGIKMS Appendix B, Theorem B.2.3(5) and §§B.4–B.5.
