# Proof of the matching of invariant pairings for a Levi triple

`nonstandardPairings` proves `NonstandardPairingsStatement`
(`Langlands/Endoscopy/LieKernel/Pairings.md`): for a Levi triple \(T\) between \(A\) and \(B\)
over a characteristic-zero nonarchimedean local field \(F\) with algebraic closure \(K\), there
are pairings \(P\) on the rational Lie algebra of \(A\) and \(Q\) on that of \(B\) with
\(Q(v',w')=P(v,w)\) whenever \(v,w\) have torus coordinates \(U,V\) under one conjugator and
\(v',w'\) have coordinates \(jU,jV\) under one conjugator, \(j\) = `T.lieMap`.

## Proof

1. `ToralAverage.exists_toralForm` gives a symmetric nondegenerate form \(p\) on the toral
   points of \(A\), invariant under the Weyl group of \(A\) and Galois equivariant
   (\(K\) is a separable closure of \(F\), as \(F\) is perfect).
2. Transport it to \(B\): \(q(U',V')=p(j^{-1}U',j^{-1}V')\)
   (`LinearMap.BilinForm.congr T.lieMap p`), so \(q(jU,jV)=p(U,V)\). It is symmetric and
   nondegenerate (`LinearMap.BilinForm.Nondegenerate.congr`).
3. Weyl invariance of \(q\): every Weyl element of \(B\) is `T.weyl w` for a Weyl element
   \(w\) of \(A\), and `lieMap_comp_weyl` gives \(j(U\circ w)=(jU)\circ w'\) with
   \(w'=\) `T.weyl w`. This
   follows from `TripleClassesProof.lieMap_changePoint`, since `T.weyl` intertwines the Weyl
   actions through the rational pullback of `T.j` (the defining property from
   `weylComparison`, inverted with `DiagramCartanProof.Intertwines.inv`).
4. Galois equivariance of \(q\): `TripleClassesProof.lieMap_galois` says that \(j\) commutes
   with the Galois actions on toral points.
5. `PairingDescent.exists_pairing` applied to \(A\) with \(p\) and to \(B\) with \(q\) gives
   \(P\) and \(Q\) with \(P(v,w)=p(U,V)\) and \(Q(v',w')=q(jU,jV)=p(U,V)\) in \(K\) for the
   given conjugators. Since `algebraMap F K` is injective, \(Q(v',w')=P(v,w)\).

## Origin

The route is the one indicated in `Langlands/Endoscopy/LieKernel/Pairings.md`: a rational form
on toral points invariant under the Weyl and Galois actions, obtained by a finite averaging
construction, transported along \(j\), which intertwines both actions, and extended to
invariant nondegenerate forms on both Lie algebras.
