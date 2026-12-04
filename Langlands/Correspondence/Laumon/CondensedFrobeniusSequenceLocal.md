# Pro-étale locality of the Frobenius sequence

Let \(k\) be finite, \(t \colon X \to \operatorname{Spec} k\) a scheme over \(k\),
and \(\Lambda\) a commutative condensed coefficient ring. Write \(p \colon \bar X \to X\)
for the geometric-fibre projection. The property in these results is
`IsoAlgebra.frobeniusSequence` for \(p^* \dashv p_*\) with
`geometricFiberProjLowerStarFrobeniusIso Λ t` as its structure isomorphism.

`frobeniusSequence_of_proetaleCover` establishes the property for a module object \(M\)
over \(\Lambda_X\) when the property holds for each pullback \(v_i^* M\) along a member
\(v_i \colon U_i \to X\) of a pro-étale cover. On \(U_i\) the structure morphism is
\(t \circ v_i\).

For a weakly étale \(v \colon U \to X\), set \(p_U \colon \bar U \to U\) and
\(\bar v \colon \bar U \to \bar X\) using the geometric-fibre square.
The proof applies `baseChangeLift` to the pullback comparison
\(p_U^* v^* \cong \bar v^* p^*\) with the compatibility
`upperStarWeilCompatible`. The underlying mate is the weakly étale base-change
isomorphism \(v^*p_* \cong p_{U*}\bar v^*\) at \(p^*M\), followed by the inverse of
the pullback comparison under \(p_{U*}\). This identifies the pulled-back
Frobenius complex with that of \(v^*M\), including the unit and the difference
endomorphism. The theorem `frobeniusSequence_map_exact_of_weaklyEtale` uses this
comparison to transfer exactness and the outer mono and epi conditions to
the image complex.

The pullbacks along the cover jointly reflect zero module objects by
`isZero_of_forall_isZero_upperStar_cover`. Their exactness reflects exactness of
the Frobenius sequence. Each \(\bar v_i^*\) is exact and preserves injectives since
it admits the exact left adjoint for a weakly étale map
(`weaklyEtaleLowerShriekUpperStarAdjunction`). The same base-change square and
`rightAcyclic_of_forall_map` reflect pushforward acyclicity of \(p^*M\).

`frobeniusSequence_of_isLocallyFree` assumes the Frobenius property for regular modules
\(\Lambda_U\) on schemes \(U \to \operatorname{Spec} k\). It proves the property for a
pro-étale locally free module object of finite rank. The free cover in `IsLocallyFree`
uses the ring object obtained by pulling back \(\Lambda_X\). The pinned dependency's
`isFree_mapMod_iff` identifies freeness there with freeness over \(\Lambda_U\) under
the coefficient pullback comparison. Each pullback is thus isomorphic to a finite
biproduct of regular modules. Zero, extension, and isomorphism closure give the
property for each pullback, to which the locality theorem applies.

The proof uses the categorical comparisons in
[IsoAlgebraFrobeniusSequenceLocal](../../CategoryTheory/IsoAlgebraFrobeniusSequenceLocal.md)
and the weakly étale base-change and free-module results in `weil-conjectures`
(`a25955cde4f85f67bef3149a6efc3efe20c22132`).
