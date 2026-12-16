# Transport of the principal triple

`PrincipalIsoStatement` concerns an isomorphism of split pinnings \(p,q\)
over the same field. The tangent map of the underlying group isomorphism
carries the pinned sum to the pinned sum, maps the Lie centralizer onto the
Lie centralizer and maps every height space onto its counterpart. The two
bases give equivalent `GoodCharacteristic` hypotheses. Under this hypothesis
the tangent map carries `principalH` and `principalMinus` to the corresponding
vectors for \(q\). Pinning-preserving automorphisms are included.

`PrincipalBaseChangeStatement` concerns any field extension \(K/k\) in the
same universe and any `SplitPinning.BaseChange K p`. Here the map \(L\)
sends \(x\) to \(1\otimes x\) followed by `Lie.schemeScalarExtension`.
It preserves brackets and the pinned sum. The \(K\)-spans of the images of
the centralizer and the individual height spaces equal the corresponding
subspaces over \(K\). Again the characteristic hypotheses are equivalent
and under them \(L\) carries the two other entries to the specified entries
over \(K\).

These formulations separate the assertions about the grading and pinned
sum, defined in every characteristic, from those about the distinguished
solution of the triple equations.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.2 p. 9 (uniqueness for a pinning) and §1.3.3 p. 11
(invariance of the triple preceding (1.3.4)),
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
Transport between pinnings, the subspace identities and field extension
are derived versions of this invariance using the tangent comparison and
the root correspondences in the split pinning data.
