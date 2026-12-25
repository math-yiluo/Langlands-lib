# Choosing rational root vectors on the prescribed chamber

`diagramRationalPinning` proves
[`DiagramRationalPinningStatement`](DiagramRationalPinning.md).
The step in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, p. 153, is completion of a prescribed rational Borel pair to a
rational pinning.

Write \(p\) for the split pinning `d.toSplitPinning` of \(D_K\). The
hypothesis identifying the ordinary Galois action `d.galoisAction σ`
with the underlying automorphism of the star action `d.starAction σ`
places each `d.galoisAction σ` in `p.basedRootDatumAut`. Thus each index
permutation preserves the support of the base. Restrict these
permutations to the support. This gives a group homomorphism \(\rho\)
from \(\operatorname{Aut}(K/F)\) to the permutations of the simple roots.
The identity and composition laws follow from those of `d.galoisAction`
on the whole root datum. The weight-map equation for roots,
`root_weightMap_apply`, shows that
\(\sigma(a) = \rho(\sigma)(a)\) for the action
`characterLattice.galoisRepresentation` of \(\sigma\) on characters of
the torus.

Apply `SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType` to
\(p\), the torus of \(d\) defined over \(F\), its inclusion `d.inclusion`,
the identity isomorphism of the torus of \(p\), and \(\rho\). The
inclusion of \(p\) is by definition the base change of `d.inclusion`,
so it agrees with the identity followed by that base change.
Character transport along the identity is the identity, so the root
equation above is the compatibility hypothesis of that construction.
The theorem `SplitPinning.galoisCompatibleRootPinningOfLocallyOfFiniteType_galois`
carries each new simple root vector \(X_a\) to \(X_{\rho(\sigma)(a)}\)
under `Lie.baseChangeGaloisEquiv`. The proof keeps every other field of
\(d\) and takes \(b = \rho(\sigma)(a)\). This gives both equalities in
`DiagramRationalVectors`.

The construction assumes only that \(D\) is locally of finite type over
\(F\) and nothing about \(K/F\). So the proof does not use the
hypotheses `CharZero F` and `IsAlgClosure F K` of the statement.
