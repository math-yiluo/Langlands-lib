# The affine diagonal of an action quotient

`Langlands.GroupScheme.FppfTorsor.quotientAffineDiagonalStatement` proves
`QuotientAffineDiagonalStatement` from [TorsorQuotientAlgebraic](TorsorQuotientAlgebraic.md).
Let an affine group scheme \(G/S\) act on a separated \(S\)-scheme \(Z\).
For an arbitrary test \(X\to S\), write \(Z_X=Z\times_S X\) and consider
two objects \((P,a)\) and \((Q,c)\) over \(X\). Thus \(P,Q\) are left fppf
\(G_X\)-torsors and \(a:P\to Z_X\), \(c:Q\to Z_X\) are equivariant. The
presheaf `diagonalFiber` of isomorphisms of these pairs is represented
by a scheme affine over \(X\).

## Evaluation on the first torsor

Take any \(Y\to X\) with a point \(p:Y\to P\) over \(X\). The local
representative `QuotientObject.Diagonal.model` is the fibre product
\[
  Q\times_{Z_X}Y \longrightarrow Y
\]
formed with \(c\) and \(a\circ p\). Only the first torsor needs a chosen
point. On any \(T\to Y\), an isomorphism of pairs sends the induced
section \(p_T\) to a section \(q\) of the second torsor with
\(c(q)=a(p_T)\).

The lemmas `section_ext` and `section_exists` prove uniqueness and existence
for this prescription in a fixed fibre. `EquivariantMap.pointEquiv` extends
\(p_T\mapsto q\) to an equivariant map of torsors. The composite with the
second target map agrees with the first by the same evaluation principle,
and `EquivariantMap.toHom` upgrades the equivariant map to an isomorphism.

The definition `send` lifts a point to a section in the restricted fibre,
applies the underlying torsor arrow, then projects back. `send_value` and
`send_exists` compare values in the pulled-back targets by projecting to
\(Z\) and to the base. To prove naturality, `compare_map` expresses the
restriction in the Hom presheaf as a commutative square with the
pseudofunctor's composition comparisons. `forget_square` passes to the
underlying torsors. Projecting the lifted point through this square gives
`transfer_natural` and hence `send_natural`. The induced maps `toModel`
are therefore natural bijections on the entire slice over \(Y\).
`localModel` packages their inverses as a representing equivalence.

## Affineness and descent

Both torsors are affine over \(X\) by `FppfTorsor.affine` applied to the
base change of \(G\). Since \(Z_X\to X\) is separated, `IsAffineHom.of_comp`
shows that \(c\) is affine from the affineness of its composite with
\(Z_X\to X\). Thus the local representative is affine over \(Y\) by base
change.

The prestack part of `quotientStackStatement` makes the Hom presheaf an
fppf sheaf. Continuity of `iteratedSliceBackward` gives the sheaf property
on the slice of schemes over \(X\). For an affine chart \(U\to X\), the
cover \(P\times_X U\to U\) is fppf with affine source and carries a point
of \(P\) by projection. The local representative there is an affine scheme,
so `affineChart` applies
`FppfQuasiAffineRepresentabilityDescent.exists_representableBy_of_baseChange`
to obtain a representative on \(U\). `LocalRepresentation.exists_representation`
glues these representatives over the affine open cover of \(X\).

Finally, `localRepresentativeIso` identifies the pullback of this global
representative to \(P\) with the local model for \(p=\mathrm{id}_P\).
The cover \(P\to X\) is quasi-compact by affineness, flat and surjective,
so fpqc descent proves affineness of the global structure morphism. The
flatness and local finite presentation used for the cover come from the
torsor definition. The theorem imposes neither hypothesis on \(G\to S\).
