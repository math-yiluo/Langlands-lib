# Category decomposition of the actual norm kernel

`Langlands.CuspidalSupport.rationalNormKernelCategoryDecomposition` proves
`Langlands.CuspidalSupport.RationalNormKernelCategoryDecompositionStatement`.
The conclusion is Renard VI.3.4, printed pp. 145–146 / PDF pp. 151–152,
in David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026. The projector sum follows IV.1.7, printed pp. 95–96
/ PDF pp. 101–102. The two assertions about the coproducts and morphisms
are those of A.IX, printed p. 268 / PDF p. 274. The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
[Statement](RationalNormKernelDecompositionStatement.md)

## Topology and compact coefficients

The entry theorem works on `H = Plancherel.rationalCommonNormKernel G`
with the subtype topology from the canonical rational-point topology.
The kernel is open, so local compactness of the rational points gives local
compactness of `H`. The kernel inherits the Hausdorff topological group
structure, second countability and the nonarchimedean group basis. The latter
gives total disconnectedness, and second countability with local compactness
gives σ-compactness. Use the Borel structure and the regular measure
`Measure.haar`. The modular character is trivial by
`rationalNormKernelUnimodular`, which gives right invariance of this measure via
`Haar.isMulRightInvariant_of_modularCharacter_eq_one`.
[Kernel topology](../Plancherel/RationalNormKernelTopology.md) ·
[Second countability](../../AlgebraicGeometry/PointTopology/RationalPointHaarProof.md) ·
[Unimodularity](../Plancherel/RationalNormKernelUnimodularProof.md)

The factors use `HasCompactSmoothDualCoefficients`. The published
`compactRepresentationCoefficientCriterion` identifies this with Renard's
IV.1.3 compact-support condition for the projected orbits
`g ↦ P_K(ρ(g⁻¹)x)`, where `P_K` is `Hecke.fixedProjection` for the
Haar-normalized subgroup indicator. The decomposition proof uses the
smooth-dual formulation directly. For each compact class `c`, the imported
`blockProjector` uses `blockIsCompl` to split the intrinsic isotypic and
annihilator subrepresentations. That complement uses compact-open cofinality
and the Haar-averaged lifting and retraction of compact irreducibles. In
particular, finite-dimensional fixed spaces give the admissibility needed in
the complement proof.
[Coefficient criterion](../Compact/CompactRepresentationCoefficientCriterionProof.md) ·
[Class projectors](../Compact/CompactIsotypicBlocks.md) ·
[Admissible complement](../CompactCoefficient/AdmissibleComplement.md)

## Identification of the factors

For the factor indexed by `some c`, `classCoproduct_iff_projector_fixed`
compares an actual smooth coproduct of class-`c` representatives with being
fixed by the class projector. The projector fixes each representative.
Naturality makes it fix the images of the coproduct legs, so the coproduct
universal property identifies it with the identity. In the other direction,
`isotypicPart_iff_blockProjector_fixed` gives an independent spanning family
of actual smooth subrepresentations in class `c`, indexed in the carrier
universe `uV`. Independence and spanning make the summation map bijective on
the underlying direct sum of submodules. `SmoothRep.cofanIsColimitOfBijective`
gives the coproduct with the actual subtype intertwiners as legs. The argument
allows empty and infinite multiplicities.
[Isotypic splitting](../Compact/CompactIsotypicSplittingProof.md) ·
[Cofan from bijective summation](../Category/DisjointConstituentCoproduct.md)

For the factor indexed by `none`, `noCompactSubquotient_iff_projector_zero`
compares the absence of nonzero compact smooth subquotients with simultaneous
vanishing of all the class projectors. The absence condition implies the
compact irreducible avoidance criterion, which gives vanishing. Conversely,
`SmoothRep.isSubquotient_iff_exists` presents any smooth subquotient `D` of `A`
by intertwiners `A ← C → D` with the first leg injective and the second
surjective. Naturality and injectivity give vanishing on `C`, and naturality
and surjectivity give vanishing on `D`. If `D` has compact smooth-dual
coefficients, `totalIsotypicSubrepresentation_eq_top_of_compactCoefficients`
exhausts it by the class projector ranges. Those ranges are all zero, forcing
`D` to be zero. The exhaustion theorem uses smooth-functional extension under
compact-open cofinality to pass compact coefficients to its irreducible
subrepresentations.
[Compact isotypic exhaustion](../CompactCoefficient/TotalCompactness.md)

## Coproduct and off-diagonal morphisms

The entry theorem obtains (KF) for `H` from
`rationalNormKernelFixedLevelFiniteness` with the statement's structural
premises. Each vector of a smooth representation is fixed by a compact open
subgroup chosen inside an open stabilizer. The annihilator description of the
projector kernels restricts the projectors acting nontrivially on that vector
to its finite fixed-level stratum. `finiteSupport_of_finite_fixedStratum`
implements this argument, so the sum `p` of the class projectors is pointwise
finite. Its idempotence and its products with each class projector follow
from the orthogonality of the class projectors.
[Fixed-level finiteness](RationalNormKernelFixedLevelFinitenessProof.md) ·
[Pointwise finiteness](../CompactCoefficient/TotalProjector.md)

Adjoin `1 - p` as the projector at `none`. The `Option` family is pointwise
finite, pairwise orthogonal and sums to the identity. The actual smooth range
objects, with their subtype intertwiners into the original representation,
form a coproduct by `SmoothRep.projectorRangeCofanIsColimit`. Its universal
map sums the compositions with the range projections on each vector. This
constructs the coproduct directly in carrier universe `uV` with the
independently sized class index. Idempotence, orthogonality and naturality
make a class projector fix its own range and vanish on the range of
`1 - p`. The two comparisons give membership in the respective factors.
[Projector range cofan](../Compact/ProjectorCofan.md)

For any ordered pair of distinct factors, one class projector fixes one
object and vanishes on the other, by orthogonality for distinct compact
classes and by the subquotient comparison for the `none` factor. Naturality
then makes every intertwiner between the objects zero. Together with the
actual coproduct this gives `Renard.IsCategoryDecomposition` for
`rationalNormKernelProductProperties G`.
[Category decomposition](../../CategoryTheory/RenardCategoryDecomposition.md)
