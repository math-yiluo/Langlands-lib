# The derived scalar evaluation commutes with source change

The hypotheses and notation are those of
[derived source changes of scalar-restricted exact geometric CM diagrams](HarrisTaylorCMGeometricSourceDerivedScalarChange.md).
This module imports [the scalar comparison square](HarrisTaylorCMGeometricSourceDerivedScalarChangeSquare.md)
and proves one public theorem,
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_sourceChange`:

```text
DP.map u_ld.hom ≫ t_fd.hom = v_fd.hom ≫ DQ.map u_kd.hom.
```

The `reassoc` attribute of the theorem also generates
`cmHarrisGeometricAssociatedRestrictedCoefficientSourceDerivedTrivialization_sourceChange_assoc`.

The proof unfolds u_id as e_id followed by the associated invariant evaluation.
It then applies a private lemma, `comparisonSquare_comp`. For functors
`R : CL ⥤ CM` and `Q : CK ⥤ CM`, it composes two commutative squares
`R.map cL ≫ eA = eB ≫ Q.map cK` and `R.map tL ≫ eT = eA ≫ Q.map tK` into
`R.map (cL ≫ tL) ≫ eT = eB ≫ Q.map (cK ≫ tK)`, by functoriality and
associativity. The two squares are the scalar comparison square of the
imported module and the derived associated-evaluation square at M_d.
