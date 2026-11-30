# Embeddings of the function field of a split cover

The module `Langlands.Correspondence.Laumon.SplitCoverEmbeddings` proves
`forall_algHom_mem_range_of_isSplitCoverAt`: let `P` be an integral finite étale cover of `𝔾_m`
split at an end `e ∈ {0, ∞}` (`IsSplitCoverAt`), `f : Y ⟶ ℙ¹` with `Y` integral, and
`j : P ⟶ Y` an open immersion with `j ≫ f = P.obj.hom ≫ (gmOpen κ).ι ≫ affineChart`. Then for
every `κ(ℙ¹)`-algebra structure on `Ω̄` compatible with `endStalkHom κ e`, every
`κ(ℙ¹)`-embedding `τ` of `κ(Y)` into `Ω̄` takes values in the end field. This is the hypothesis of
`ramificationIndex_eq_one_of_forall_algHom_mem_endField`.

Proof. Through the isomorphism of function fields of the open immersion `j`
(`functionFieldMap_bijective_of_isOpenImmersion`), `τ` gives a ring map `β : κ(P) → Ω̄` whose point
`Spec Ω̄ → P` lies over `gmEndPoint κ e`: composed with `j ≫ f` it is the point of the algebra
structure, which is the geometric end point (`specMap_algebraMap_comp_fromSpecStalk_eq_gmEndPoint`),
and the chart `𝔾_m → ℙ¹` is a monomorphism. By splitness the values of `β` on global sections of
`P` lie in the end field, hence all its values (`mem_fieldRange_of_forall_germ`: `κ(P)` is the
fraction field of `Γ(P)`).
