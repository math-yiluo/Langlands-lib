# Specialization of the equivariant normalization defect

`Langlands.AlgebraicGeometry.fibrewiseDefectSpecialization` proves [the specialization inequality and its consequences for strata](FibrewiseDefectSpecialization.md). The proof uses a bounded model over a valuation ring. It allows the residue characteristic to divide the group order.

## An invariant bound

For the finite flat cover $q:Y\to X$ over $x:X\to A$, choose its discriminant divisor on $X$ with ideal $D$. Its pullback to $Y$ is a finite relative divisor by `IsFiniteRelativeDivisor.cover`. It bounds every simultaneous normalization after base change by `IsDiscriminantDivisor.admitsBound`. Each automorphism in the action is over $X$, so it preserves this pulled back ideal. The family $Y\to A$ is proper and its geometric base changes are reduced curve families by `IsGenericallyEtaleCurveCover.reducedCurveFamily`.

## Comparing invariant dimensions

These are the hypotheses for `DefectSpecialization.specialization` in [Valuation](FibrewiseDefectSpecialization/Valuation.md). The valuative criterion supplies a valuation domain whose fraction field gives the more general point. Passing to a common algebraically closed extension at the special point leaves the defect unchanged. On each geometric curve, [Fibre](FibrewiseDefectSpecialization/Fibre.md) chooses a normalization and lifted action attaining the least defect in the definition.

Extend the generic numerator inside the invariant bound by schematic closure and form its blowup. The quotient sections of this model are finite free and commute with passage to either field by [Sections](FibrewiseDefectSpecialization/Sections.md). The generic comparison with the chosen normalization is an isomorphism. On the special fibre the numerator of the full normalization contains the specialized numerator, which yields a map from the normalization to the model. [Injection](FibrewiseDefectSpecialization/Injection.md) proves that the induced map on quotient sections is injective. [Comparison](FibrewiseDefectSpecialization/Comparison.md) supplies the lifts and the commutative squares that make these comparisons equivariant.

After tensoring with the dual of the scalar extension of the coefficient lattice, the fixed vectors are the kernel of the simultaneous differences from the identity. [Linear](FibrewiseDefectSpecialization/Linear.md) shows that this kernel can only grow in dimension under specialization. Equivariance and the injection on the special fibre give the required inequality for the two chosen defects.

## Consequences for strata

Let $B\to A$ be any base change and suppose the labels of a frontier stratification carry the given geometric values. An algebraic closure of the residue field yields a geometric point above every point of $B$. Specialization is preserved by the map to $A$, so the inequality holds for the label values at any two points of $B$ related by specialization.

For a label $j$, the generic point of the closure of its irreducible stratum has label $j$. Indeed the frontier formula gives one inequality. For the other, any point of that stratum is a specialization of the generic point and therefore belongs to the closure of the stratum containing the generic point. Apply the frontier formula again. Now if $i\le j$, this generic point specializes to a point of stratum $i$, so $d(j)\le d(i)$. Finally apply `FrontierStratification.monotone_loci` with the dual order on the natural numbers. This gives closed upper level sets and locally closed equality loci.
