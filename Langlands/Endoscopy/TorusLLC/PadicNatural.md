# A natural correspondence over p-adic fields

For a p-adic field $F$ with its canonical topology, `padicCorrespondence`
assigns a homomorphism from ordinary continuous cocycles to continuous
characters of $T(F)$ to each torus $T$. It satisfies
`IsNaturalCorrespondence` for the actual nonarchimedean Weil projection.

Choose a [finite Galois splitting field](../../Geometry/Building/KPZeroDatumConstruction.md)
inside the algebraic closure and a section of the Weil quotient. The
[ordinary correspondence](PadicOrdinary.md) exists for these data since a
torus is affine and smooth. For any other finite Galois splitting field
and section, apply the same construction there and at the compositum.
[Splitting persists under extension](../../GroupScheme/Torus/WeilProductRestrictionFactorization.md),
and [comparison in towers](PadicTransfer.md) identifies both abstract
characters with the character at the compositum for each cocycle. Thus
`padicCorrespondence_matches` holds with every such choice of field and
section.

For a morphism of two tori, use the compositum of their splitting fields
and a single section there. The [common-field naturality formula](GeometricFactor.md)
then identifies the character of a pulled back cocycle with the pullback
of the character. Together with the ordinary correspondence for each torus
this gives `padicCorrespondence_natural`.
