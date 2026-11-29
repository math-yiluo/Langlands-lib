# Weil restriction of induced tori

This file proves that Weil restriction along a finite separable field
extension \(L/k\) takes induced \(L\)-tori to induced \(k\)-tori. The
Weil restriction is the actual one, `AffineWeil.commGroupScheme k L`. The
main step is transitivity of Weil restriction for the multiplicative
group:
\[
\operatorname{Res}_{L/k}\bigl(\operatorname{Res}_{P/L}\mathbb{G}_m\bigr)
  \;\cong\; \operatorname{Res}_{P/k}\mathbb{G}_m
\]
for a finite projective \(L\)-algebra \(P\). Transitivity follows
directly from the functor-of-points description of Weil restriction. For
that description see Bosch–Lütkebohmert–Raynaud, *Néron Models* (1990),
§7.6. That inducedness is preserved is the fact used in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Appendix B.6: the Weil
restriction \(\operatorname{Res}_{L/K}(T_L)\) of an induced \(T_L\) is
induced.

## Statements

Namespace `Langlands.GroupScheme.AffineWeil.WeilGmTransitivity`. Here
\(k \to L \to P\) is a tower of commutative rings.

- `groupSchemeMap_id`: the group-scheme homomorphism that
  `Corepresented.groupSchemeMap` attaches to the identity natural
  transformation of a corepresented group functor is the identity.
- `tensorEquiv`: the cancellation isomorphism
  \(P \otimes_L (L \otimes_k R) \cong P \otimes_k R\) of \(L\)-algebras
  (`Algebra.TensorProduct.cancelBaseChange`). `tensorEquiv_tmul` computes
  it on pure tensors, and `tensorEquiv_naturality` shows it is natural in
  the \(k\)-algebra \(R\).
- Instances `weilGm_isAffine` and `weilGm_locallyOfFiniteType`: for a
  finite projective \(A\)-algebra \(B\), `WeilGm.groupScheme
  (CommRingCat.of A) B` is affine and locally of finite type. The second
  holds because the group scheme is smooth (`WeilGm.smooth`).
- `pointEquiv` and `pointEquiv_naturality`: for a \(k\)-algebra \(R\),
  the \(R\)-points of \(\operatorname{Res}_{L/k}(\operatorname{Res}_{P/L}
  \mathbb{G}_m)\) are \((P \otimes_L (L \otimes_k R))^\times\). Tensor
  cancellation identifies them with \((P \otimes_k R)^\times\), the
  \(R\)-points of \(\operatorname{Res}_{P/k}\mathbb{G}_m\). This
  identification is natural in \(R\).
- `pointIso`: the resulting isomorphism of point functors.
- `iso`: the transitivity isomorphism of group schemes
  `AffineWeil.groupScheme k L (WeilGm.groupScheme L P) ≅
  WeilGm.groupScheme k P`, for \(L/k\), \(P/L\) and \(P/k\) finite
  projective.

Namespace `Langlands.GroupScheme.WeilGm`:

- `isInducedTorus_pi_intermediateField`: let \(M/k\) be a finite Galois
  extension and \(E_i\) a finite family of intermediate fields. Then the
  Weil restriction of \(\mathbb{G}_m\) from \(\prod_i E_i\) to \(k\) is an
  induced torus.
- `isInducedTorus_pi_of_finite_separable`: the same conclusion for any
  finite family of finite separable field extensions \(F_i/k\).

Namespace `Langlands.GroupScheme`:

- `CommGroupScheme.toGrpIso`: an isomorphism of commutative group schemes
  gives an isomorphism of the underlying group schemes.
- `IsInducedTorus.exists_weilGm_iso`: an induced torus \(U\) over a
  field \(L\) is isomorphic to `WeilGm.commGroupScheme L (∀ i, E i)`. Here
  \(E_i\) is a finite family of intermediate fields of a finite Galois
  extension of \(L\).
- `IsInducedTorus.isAffine` and `IsInducedTorus.locallyOfFiniteType`: an
  induced torus over a field is affine and locally of finite type.

Namespace `Langlands.GroupScheme.AffineWeil`:

- `isInducedTorus_commGroupScheme`: let \(L/k\) be a finite separable
  field extension and \(U\) an induced \(L\)-torus that is affine and
  locally of finite type. Then `commGroupScheme k L U.toGrp`, the Weil
  restriction \(\operatorname{Res}_{L/k}U\), is an induced \(k\)-torus.
- `isInducedTorus_commGroupScheme_of_isInduced`: the special case
  \(U = T_L\), the base change of a commutative \(k\)-group scheme \(T\).
  If \(T_L\) is induced, then
  \(\operatorname{Res}_{L/k}(T_L)\) is induced. The base change in the
  hypothesis is `(CommGroupScheme.baseChange (algebraBaseMap k L)).obj T`,
  the form used by `IsWeaklyInducedTorus`. The conclusion uses
  `GaloisPointComparison.baseChanged k L T.toGrp`, the form used by
  `GaloisNorm.norm`.

## Proofs

**Transitivity.** Both sides are corepresented group functors on
\(k\)-algebras. The left side is corepresented by
`AffineWeil.corepresentableBy`, the right by `WeilGm.corepresentableBy`.
`Corepresented.affinePointsEquiv` identifies the points of the inner
restriction \(\operatorname{Res}_{P/L}\mathbb{G}_m\) over
\(L \otimes_k R\) with \((P \otimes_L (L\otimes_k R))^\times\). Then
`Units.mapEquiv` of `tensorEquiv` gives `pointEquiv`. Naturality comes
from `Corepresented.affinePointsEquiv_naturality` and
`tensorEquiv_naturality`; the latter is proved by induction on tensors.
`Corepresented.groupSchemeMap` turns the natural isomorphism `pointIso`
and its inverse into group-scheme homomorphisms. They are mutually
inverse by `Corepresented.groupSchemeMap_comp` and `groupSchemeMap_id`.
The identity case `groupSchemeMap_id` is checked on affine points with
`Corepresented.hom_ext_affinePoints`.

**Products of fields.** Let \(M/k\) be finite Galois and
\(P = \prod_i E_i\). The decomposition
`productEmbeddingDecomposition k M E` splits
\(\operatorname{Res}_{P/k}\mathbb{G}_m\) over \(M\)
(`WeilGm.decompositionIso`). Its characters are identified with
\(\mathbb{Z}\)-valued functions on the embeddings
\(\coprod_i \operatorname{Hom}_k(E_i, M)\)
(`productEmbeddingCharacterEquiv`). Under this identification,
\(\operatorname{Gal}(M/k)\) acts by permuting the embeddings
(`galoisRepresentation_productEmbeddingCharacterEquiv_symm`,
`productEmbeddingPermutation`). So the standard basis of the function
lattice is a permutation basis, which is the definition of an induced
torus.

For arbitrary finite separable \(F_i/k\), embed every \(F_i\) into the
separable closure of \(k\) (`IsSepClosed.lift`). Let \(M\) be the normal
closure of the compositum of the images. Then \(M/k\) is finite Galois
and each \(F_i\) is isomorphic to an intermediate field of \(M/k\). The
\(k\)-algebra isomorphism \(\prod_i F_i \cong \prod_i E_i\) gives an
isomorphism of Weil restrictions (`WeilGm.congrIso`), and
`IsInducedTorus.of_iso` transfers inducedness.

**Induced tori over a field.** The definition of `IsInducedTorus` provides
a finite Galois splitting extension \(M/L\).
`inducedTorusWeilDecomposition` then gives an isomorphism
\(U \cong \operatorname{Res}_{(\prod_i E_i)/L}\mathbb{G}_m\) with
\(E_i\) intermediate fields of \(M/L\). The total space of the right
side is affine and smooth (`weilGm_isAffine`, `WeilGm.smooth`). Being
affine transfers along the isomorphism by `IsAffine.of_isIso`. Being
locally of finite type transfers because the structure morphism of \(U\)
factors as an isomorphism followed by that of the right side
(`Over.w`).

**Weil restriction of induced tori.** Write
\(U \cong \operatorname{Res}_{P/L}\mathbb{G}_m\) with
\(P = \prod_i E_i\) as above, and regard \(M\) and \(P\) as
\(k\)-algebras through \(L\). Weil restriction is functorial
(`AffineWeil.map`, `AffineWeil.map_comp`, `AffineWeil.map_id`), so this
isomorphism gives
\(\operatorname{Res}_{L/k}U \cong \operatorname{Res}_{L/k}
\operatorname{Res}_{P/L}\mathbb{G}_m\). This is
\(\operatorname{Res}_{P/k}\mathbb{G}_m\) by `iso`. Each \(E_i\) is
finite and separable over \(k\) (`Module.Finite.trans`,
`Algebra.IsSeparable.trans`). So `isInducedTorus_pi_of_finite_separable`
shows the last group is induced. The product is reindexed from `Fin n`
to `ULift (Fin n)` to match universe levels (`AlgEquiv.piCongrLeft`).
`IsInducedTorus.of_iso` concludes. The special case
`isInducedTorus_commGroupScheme_of_isInduced` applies this to
\(U = T_L\). The two base-change constructions of \(T_L\) agree
definitionally.
