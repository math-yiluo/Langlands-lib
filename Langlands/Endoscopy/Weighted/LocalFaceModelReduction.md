# Integral face embeddings from the integral isomorphism theorem

For every nonarchimedean local field `F` of prime characteristic `p` and every finite unramified
quotient `π : UnramifiedQuotient F Γ`, the theorem
`Langlands.Endoscopy.Weighted.localFaceModel_of_reductiveModelTorusIso` proves
`IntegralModel.ReductiveModelTorusIsoStatement.{u} → LocalFaceModelStatement.{u, v, a, b, c} π p`.

`LocalFaceModelStatement` (module `Langlands.Endoscopy.Weighted.LocalFaceModelExistence`) asks
for a `LocalLevi.FaceModel`. This includes a closed immersion of the integral model of the second ambient
group into that of the first whose generic fibre represents the centralizer of the cocharacter
`ν`, with a torus isomorphism compatible with the inclusions and pulling back characters by
`d`. `IntegralModel.ReductiveModelTorusIsoStatement` (module
`Langlands.GroupScheme.IntegralModel.ReductiveModelTorusIsoStatement`) is an integral,
torus-adapted form of the Isomorphism Theorem for reductive group schemes (Conrad, *Reductive
group schemes*, Theorem 6.1.17). This module takes that statement as a hypothesis and does not
prove it.

## Proof

Fix `C`, `C'`, the integrality hypotheses `h`, `h'` and the data `ν`, `d`, `r` of the
statement.

1. *Generic fibre.* `LocalLevi.exists_genericFace` (module
   `Langlands.Endoscopy.Weighted.LocalFaceModelGeneric`) gives `j : C'.G ⟶ C.G` representing the
   centralizer of `C.torusMap ν`, and `iso : C.P.torus ≅ C'.P.torus` with
   `groupHom iso.hom ≫ C'.P.inclusion ≫ C'.i ≫ j = C.P.inclusion ≫ C.i` and the weight equation
   required by `FaceModel`.
2. *Integral tori and cocharacter.* The field `torus` of `C.Integral` gives a smooth
   `𝒪[F]`-torus `T` with a closed immersion `jT` into the integral model `C.B.group` whose special
   fibre is a maximal torus, and an identification `t` of its generic fibre with `C.P.torus`
   under which the generic fibre of `jT` is the torus inclusion `C.P.inclusion ≫ C.i`. The same
   field of `C'.Integral` gives `T'`, `jT'`, `t'` for `C'`. `IntegralModel.torusModelCocharacter`
   extends `ν` to a cocharacter `τ₀` of `T` over `𝒪[F]`, so `χ = τ₀ ≫ jT` is an integral
   cocharacter of `C.B.group` with `C.B.genericCocharacter χ = C.torusMap ν`.
3. *Closedness of `j`.* By `C.B.isRepresentedBy_cellLeviHom χ` the centralizer of `C.torusMap ν`
   is also represented by the closed subgroup `C.B.cellLeviHom χ`. Two representatives of one
   subgroup functor differ by an isomorphism (`isoOfIsRepresentedBy`), so `j` is a closed
   subgroup.
4. *The integral centralizer.* `IntegralModel.DynamicCentralizer.model C.B χ j` is an integral
   model `Z` of `C'.G` given by the centralizer of `χ` in `C.B.group`, with generic fibre identified with
   `C'.G` through `j`. Its inclusion `IntegralModel.DynamicCentralizer.inclusion` is a
   homomorphism of integral models over `j` and a closed subgroup. `Z` is smooth because `C.B` is
   (`Dynamic.smooth_affineCentralizer_overRing`), and its special fibre is the centralizer of the
   reduced cocharacter in the connected reductive special fibre of `C.B`, hence connected
   reductive (`dynamicCentralizerReductive`). The torus `T` centralizes `χ`, so `jT` factors as
   `jS` followed by the inclusion of the centralizer (`Dynamic.torusFactor`). The map `jS` is a closed
   subgroup and its special fibre is a maximal torus of the special fibre of `Z`
   (`IsClosedSubgroup.of_comp`, `IsMaximalTorus.of_comp`).
5. *Tori of `C'.B` and `Z`.* Put `τ = t' ≪≫ iso.symm ≪≫ t.symm : T'_F ≅ T_F`. Then
   `C'.B.genericTorusMap T' jT' = groupHom τ.hom ≫ Z.genericTorusMap T jS`. Since `j` represents
   a subgroup functor, it suffices to check this after composing with `j`
   (`IsRepresentedBy.hom_ext`), where it follows from the torus equation of step 1, the
   compatibility of `Z.genericIso` with `j` and the generic-fibre descriptions of `jT` and `jT'`.
6. *Integral isomorphism.* The hypothesis `ReductiveModelTorusIsoStatement`, applied with
   `G = H = C'.G`, `M = C'.B`, `N = Z`, the tori `T'` and `T` with closed immersions `jT'` and
   `jS`, the isomorphism `τ` and `f` the identity, gives `f' : C'.G ≅ C'.G`, an isomorphism of
   integral models `Φ : C'.B.Iso Z f'`, and
   `C'.B.genericTorusMap T' jT' ≫ f'.hom = groupHom τ.hom ≫ Z.genericTorusMap T jS`. Comparing
   with step 5 and cancelling the isomorphism `t'` gives the identity
   `C'.P.inclusion ≫ C'.i ≫ f'.hom = C'.P.inclusion ≫ C'.i`.
7. *The face model.* Take `j` of the face model to be `f'.hom ≫ j`. It represents the
   centralizer because `f'` is an isomorphism. Take the integral model homomorphism
   `Φ.toHom.comp incl`, a closed subgroup as an isomorphism followed by a closed subgroup, and the
   torus isomorphism `iso` of step 1. The torus equation follows from step 6 and step 1, and the
   weight equation is that of step 1.
