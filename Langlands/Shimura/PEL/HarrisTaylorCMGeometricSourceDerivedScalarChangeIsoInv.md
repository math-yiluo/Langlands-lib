# The inverse derived source change of the scalar-restricted diagram

The hypotheses and notation are those of
[derived source changes of scalar-restricted exact geometric CM diagrams](HarrisTaylorCMGeometricSourceDerivedScalarChange.md).
This module imports [the definition of v_fd](HarrisTaylorCMGeometricSourceDerivedScalarChangeIso.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedChangeIso_inv`:

```text
v_fd.inv = σQ.hom.app B_k ≫ s_kl.map v_f.inv ≫ σP.inv.app B_l.
```

The module first proves a private lemma, `changeComparison_inv_app`, with the
same data and assumption as the lemma of
[the forward map](HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoHom.md):
functors PL, PK, Q, DR, DI, R and I, natural isomorphisms
`A : PL ⋙ DR ≅ R ⋙ Q` and `B : PK ⋙ DI ≅ I ⋙ Q`, an isomorphism
`e : R.obj x ≅ I.obj y`, and an isomorphism c with
`c = A.app x ≪≫ Q.mapIso e ≪≫ (B.app y).symm`. It states

```text
c.inv = B.hom.app y ≫ Q.map e.inv ≫ A.inv.app x.
```

Its proof substitutes the assumption, expands the inverse of the composite and
the image of the inverse of e, and reassociates. The theorem of the module is
this lemma for `A = σP` and `B = σQ`, so that the functor Q of the lemma is
s_kl, with `e = v_f` and `c = v_fd`. The assumption holds by `rfl`, because
v_fd is defined as this composite.

[The reassociated variant](HarrisTaylorCMGeometricSourceDerivedScalarChangeIsoInvAssoc.md)
is generated in a module of its own.
