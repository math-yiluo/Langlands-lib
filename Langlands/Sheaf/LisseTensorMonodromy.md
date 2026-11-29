# Monodromy of tensor products of lisse sheaves

Module `Langlands.Sheaf.LisseTensorMonodromy`, namespace `AlgebraicGeometry.ProEtale`. It
restates the tensor comparison of `Langlands.Sheaf.LisseTensorStalk` at an arbitrary geometric
point `t : Spec Ω̄ ⟶ Y` of a scheme `Y`, for lisse sheaves and a monodromy `M`. It follows the
field case in `Langlands.Correspondence.Laumon.FieldMonodromyLadic`.

- `lisseTensor G H` is the lisse sheaf `G ⊗_{ℚ̄_ℓ} H`: the underlying sheaf is
  `(Mod.tensorLeft H.obj).obj G.obj`, lisse by `IsAdicLisseSheaf.tensorLeft`.
- `lisseTensorStalkMap t G H : G_t ⊗ H_t → (G ⊗ H)_t` is the comparison
  `AlgebraicGeometry.ProEtale.tensorStalkMap` composed with
  `AlgebraicGeometry.WeilCoefficients.tensorRestrict`. It is bijective
  (`lisseTensorStalkMap_bijective`), by `isIso_tensorStalkMap` at the point with values in the
  algebraically closed field `Ω̄`. `lisseTensorStalkEquiv` is the resulting linear isomorphism.
- `lisseTensorStalkMap_rep`: the comparison carries `(M.rep t G).tprod (M.rep t H)` to
  `M.rep t (lisseTensor G H)`, by `LisseMonodromy.mono_tensorStalkMap` on pure tensors.
- `LisseMonodromy.IsEquivalenceAt.nonempty_iso_lisseTensor`: if `M` is an equivalence at `t`,
  the stalks of `G` and `H` are identified with representations `ρA` and `ρB` of
  `π₁(Y, t) = Aut (fiber t)`, and the stalk of `T` is identified with `ρA ⊗ ρB`, all compatibly
  with the monodromy, then `T ≅ lisseTensor G H`. The proof composes the identifications with
  `lisseTensorStalkEquiv` and applies
  `AlgebraicGeometry.ProEtale.LisseMonodromy.IsEquivalenceAt.nonempty_iso_of_stalkEquiv`.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
