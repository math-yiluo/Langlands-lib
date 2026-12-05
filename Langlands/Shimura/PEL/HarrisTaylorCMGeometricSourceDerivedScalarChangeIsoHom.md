# The forward derived source change of the scalar-restricted diagram

The hypotheses and notation are those of
[derived source changes of scalar-restricted exact geometric CM diagrams](HarrisTaylorCMGeometricSourceDerivedScalarChange.md).
This module imports [the definition of v_fd](HarrisTaylorCMGeometricSourceDerivedScalarChangeIso.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedChangeIso_hom`:

```text
v_fd.hom = σP.hom.app B_l ≫ s_kl.map v_f.hom ≫ σQ.inv.app B_k.
```

The module first proves a private lemma, `changeComparison_hom_app`. Let
`PL : SL ⥤ DL`, `PK : SK ⥤ DK`, `Q : SM ⥤ DM`, `DR : DL ⥤ DM`,
`DI : DK ⥤ DM`, `R : SL ⥤ SM` and `I : SK ⥤ SM` be functors. Take natural
isomorphisms `A : PL ⋙ DR ≅ R ⋙ Q` and `B : PK ⋙ DI ≅ I ⋙ Q`, objects x of SL
and y of SK, an isomorphism `e : R.obj x ≅ I.obj y`, and an isomorphism
`c : (PL ⋙ DR).obj x ≅ (PK ⋙ DI).obj y` with

```text
c = A.app x ≪≫ Q.mapIso e ≪≫ (B.app y).symm.
```

The lemma states

```text
c.hom = A.hom.app x ≫ Q.map e.hom ≫ B.inv.app y.
```

Its proof substitutes the assumption and concludes by `rfl`. The theorem of the
module is this lemma for `A = σP` and `B = σQ`, so that the functor Q of
the lemma is s_kl, with `e = v_f` and `c = v_fd`. The
assumption holds by `rfl`, because v_fd is defined as this composite.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoHomAssoc.md)
is generated in a module of its own.
