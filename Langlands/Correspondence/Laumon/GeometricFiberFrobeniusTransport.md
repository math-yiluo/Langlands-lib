# The geometric-fibre Frobenius on the underlying sheaf

Let \(p \colon Y \to X\) be weakly étale, \(\Lambda\) a commutative condensed coefficient ring
and \(M\) a module object over \(\Lambda_X\).
`Langlands.Henniart.Laumon.pullPushRestrictionIso` identifies the underlying abelian sheaf of
\(p_*p^*M\) with the direct image of the localization restriction of the underlying abelian
sheaf of \(M\). On a pro-étale object \(V \to X\), the latter evaluates \(M\) on
\(V \times_X Y \to X\). The isomorphism first forgets the coefficient structure of the
pullback via `upperStarForgetIso`, then uses `upperStarIsoRestriction` to model pullback by
restriction.

`unit_comp_pullPushRestrictionIso` gives the unit of the localization adjunction after this
identification. On \(V\) the unit restricts sections along \(V \times_X Y \to V\).
For any \(s \colon Y \to Y\) with \(p \circ s = p\),
`unitTransport_comp_pullPushRestrictionIso` identifies `unitTransport` along \(s\) with
restriction along the induced map of \(V \times_X Y\). The proofs apply `forget_map_unit_app`
and `forget_map_unitTransport_app_eq` and cancel the two comparison isomorphisms.

`transportAut_geometricFiberWeilLowerStar_eq_unitTransport` applies when \(p\) is the
geometric-fibre projection for \(t \colon X \to \operatorname{Spec} k\) over a finite field
and \(s\) is geometric Galois Frobenius. It identifies the automorphism used in
[CondensedGeometricFiberFrobeniusSequence](CondensedGeometricFiberFrobeniusSequence.md) with
the unit transport along \(s\).
Expanding the mate in `IsoAlgebra.transportAut` gives the adjoint of a conjugate of the
counit acted on by \((s^{-1})_*\). Naturality of the comparison \(s^* \cong (s^{-1})_*\)
rewrites that conjugate using \(s^*\).
The result is the adjoint formula in `unitTransport_app_eq` with the pullback comparison
\(p^* \cong s^*p^*\) induced by \(p \circ s = p\).

The restriction and unit transport constructions are from `weil-conjectures`
(`a25955cde4f85f67bef3149a6efc3efe20c22132`), in
`SixFunctors.ProEtale.ModuleObject.GaloisTraceInfinite.UnitTransport` and
`SixFunctors.ProEtale.ModuleObject.Derived.GaloisActionUnitTransportInputs`.
