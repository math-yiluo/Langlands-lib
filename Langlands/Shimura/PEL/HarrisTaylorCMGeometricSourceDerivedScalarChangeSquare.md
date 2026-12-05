# The derived scalar comparison commutes with source change

The hypotheses and notation are those of
[derived source changes of scalar-restricted exact geometric CM diagrams](HarrisTaylorCMGeometricSourceDerivedScalarChange.md).
This module imports [the definition of v_fd](HarrisTaylorCMGeometricSourceDerivedScalarChangeIso.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_sourceChange`:

```text
DP.map e_ld.hom ≫ a_fd.hom = v_fd.hom ≫ DQ.map e_kd.hom.
```

The `reassoc` attribute of the theorem also generates
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedIso_sourceChange_assoc`.

The proof uses two private lemmas. The first, `singleComparison_square`,
proves the corresponding calculation for arbitrary functors equipped with
single-degree comparison isomorphisms. It uses naturality of the two
comparisons, cancels each associated-object comparison with its inverse, and
applies the ordinary square inside the target single-degree functor. The
second, `exactSingleComparison_square`, specializes it to exact functors
between abelian categories and their derived functors. There, the associated
source change is computed by `exactDerivedSquareIso_hom_app_single`. The
theorem of the module applies the second lemma to the actual associated source
functors, the restriction P and reindexing Q, and the ordinary scalar
source-change square
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceIso_sourceChange`.
