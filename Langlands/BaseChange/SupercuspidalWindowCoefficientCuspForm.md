# Cut-off coefficients of supercuspidal representations are cusp forms

`Langlands.BaseChange.supercuspidalWindowCoefficientCuspForm` proves
`SupercuspidalWindowCoefficientCuspFormStatement` at the independent universes `{u, v, uW}`.
For a smooth dual form `ℓ` and a vector `w`, it constructs the Schwartz–Bruhat function

\[
x\longmapsto b_m(x)\,\psi(\det x)\,\ell(\tau(x^{-1})w),
\qquad
b_m(x)=\mathbf{1}_{[0,m)}\bigl(\operatorname{ord}_F N_{E/F}(\det x)\bigr).
\]

The finite extension may be \(E=F\). [Statement](SupercuspidalWindowCoefficientCuspFormStatement.md)

## Compact support on each determinant fiber

`LocalField.FiniteExtension.valuativeRel` supplies the valuative relation on \(E\), and
`LocalField.FiniteExtension.isLocalField_of_isModuleTopology` supplies the local-field structure
for its given topology. `LocalFieldData.ofInstances` bundles these structures on both fields for
use with `LocalFieldData.ordUnits` and `LocalFieldData.determinantNorm`.
[Finite extensions](../LocalField/FiniteExtension.md),
[module topology](../LocalField/FiniteExtensionModuleTopology.md),
[local field data](../LocalField/LocalFieldData.md),
[order on units](../AllField/Group/GL/UnramifiedCharacter.md),
[determinant norm](../AllField/Group/GL/NormalizedCharacter.md)

On \(E^\times\), put \(\nu(a)=\operatorname{ord}_F N_{E/F}(a)\) and
\(K=\ker(\operatorname{ord}_E)\). The subgroup \(\ker\nu\) is open by
`continuous_algebraNorm_of_isModuleTopology`, `LocalFieldData.ker_ordUnits`, and
`LocalFieldData.isOpen_ker_normalizedAbsUnits`. The subgroup \(K\) is compact by
`LocalFieldData.ord_eq_zero_iff_normalizedAbs` and
`LocalFieldData.isCompact_normalizedAbs_eq_one_units`.
`Subgroup.quotient_finite_of_isOpen` gives \(K\cap\ker\nu\) finite index in \(K\).
`Subgroup.pow_index_mem` puts the corresponding power of each element of \(K\) in
\(\ker\nu\), so its image under \(\nu\) is zero by torsion-freeness of \(\mathbb Z\).
[Continuity of the norm](DeterminantWindow.md),
[order-zero kernel](../AllField/Group/GL/UnramifiedCharacter.md),
[openness of the kernel](../AllField/Group/GL/NormalizedCharacter.md),
[compactness of units of absolute value one](../AllField/LocalField/SmoothCharacterNormProof.md),
[Mathlib, open subgroups](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/OpenSubgroup.lean),
[Mathlib, powers and subgroup index](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/GroupTheory/OrderOfElement.lean)

For the reverse inclusion, let \(b\in E^\times\) be the image of a uniformizer of \(F\).
`Algebra.norm_algebraMap`, `LocalFieldData.ord_zpow`, and
`LocalFieldData.ord_uniformizer` give \(\nu(b)=[E:F]\).
For \(a\in\ker\nu\), the element
\(a^{\operatorname{ord}_E b}b^{-\operatorname{ord}_E a}\) belongs to \(K\).
Applying \(\nu\) shows \([E:F]\operatorname{ord}_E a=0\), hence \(a\in K\).
`LocalFieldData.ker_ordUnits` then identifies \(\ker(\nu\circ\det)\) with the
determinant-unit subgroup.
[Local-field arithmetic](../LocalField/LocalFieldArithmetic.md),
[Mathlib, algebra norm](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Norm/Defs.lean)

For a nonempty fiber of \(\nu\circ\det\), choose a representative \(r\) and write \(x=rh\) with
\(h\) in that subgroup. The inverse coefficient there is
\(\ell(\tau(h^{-1})\tau(r^{-1})w)\).
`Langlands.AllField.GodementJacquet.hasCompactSupport_determinantUnit_coefficient` gives compact
topological support for \(z\mapsto\ell(\tau(z)\tau(r^{-1})w)\) on the subgroup. Its image
under \(z\mapsto rz^{-1}\) is compact and contains every point of the fiber where the inverse
coefficient is nonzero. An empty fiber uses the empty compact set. By `Set.finite_Ico`, only
finitely many integer fibers meet the window. The union of their compact sets contains the
support of the weighted coefficient, so `HasCompactSupport.of_support_subset_isCompact` gives
compact topological support.
[Determinant-unit coefficient theorem](../AllField/Representation/GodementJacquet/SupercuspidalCoefficientTests.md),
[Mathlib, finite intervals](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Order/Interval/Finset/Defs.lean),
[Mathlib, compact support](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Support.lean)

Local constancy follows from `matrixCoefficient_isLocallyConstant` for the smooth vector
\(w\), `continuous_inv`, `Matrix.GeneralLinearGroup.continuous_det`, local constancy of
\(\psi\), and `isLocallyConstant_determinantWindow`. Local constancy and compact support give
the Schwartz–Bruhat witness.
[Matrix coefficients](../Representation/MatrixCoefficient/LawsProof.md),
[determinant window](DeterminantWindow.md),
[Schwartz–Bruhat functions](../HarmonicAnalysis/Basic.md),
[Mathlib, general linear group topology](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Group/Matrix.lean)

## Vanishing constant terms

Let \(U\) be the unipotent radical of a standard block parabolic with at least two blocks.
Its elements have determinant one by `GeneralLinear.determinant_blockParabolic`, since their
Levi projection is the identity. For any \(x,y\), the map \(u\mapsto xuy\) is a closed
embedding by `BlockShape.isClosed_unipotentSubgroup` and the two translation homeomorphisms.
Its image lies in the determinant fiber of \(xy\). `IsClosedEmbedding.isCompact_preimage`
pulls the compact bound on that fiber back to \(U\). The pulled-back inverse coefficient is
locally constant for every input vector \(z\), so
`Continuous.integrable_of_hasCompactSupport` gives integrability for every Haar measure on
\(U\) with its induced Borel structure.
[Block determinant](../Group/GL/BlockDeterminant.md),
[closed unipotent subgroup](../Group/GL/Blocks.md),
[Mathlib, compact preimages](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean),
[Mathlib, compact support and integrability](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LocallyIntegrable.lean)

Fix \(x,y\) and a Haar measure \(\mu\) on \(U\). The scalar integrals define a linear form
\[
L(z)=\int_U\ell\bigl(\tau((xuy)^{-1})z\bigr)\,d\mu(u).
\]
For \(h\in U\), replacing \(z\) by \(\tau(xhx^{-1})z\) replaces \(u\) in the integrand by
\(h^{-1}u\). `integral_mul_left_eq_self` makes \(L\) invariant under \(xUx^{-1}\).
`Jacquet.lift` and `Jacquet.lift_mk` factor \(L\) through the coinvariants of that subgroup.
The parabolic is proper by
`CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top`, so these coinvariants are
zero by `GeneralLinear.IsSupercuspidal` and \(L=0\).
[Mathlib, Haar invariance of the integral](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Group/Integral.lean),
[Jacquet quotient](../Representation/Jacquet/Coinvariants.md),
[proper block parabolics](../Representation/CuspidalSupport/JacquetVanishingSubgroups.md),
[supercuspidality](../Representation/Classification/Supercuspidal.md)

Since \(\det(xuy)=\det(xy)\), the determinant weight on this integral is the fixed scalar
\(b_m(xy)\psi(\det(xy))\). The weighted coefficient is integrable on \(U\) and its integral
equals this scalar times \(L(w)=0\). These are the two clauses of `HasVanishingConstantTerms`.
[Vanishing constant terms](CuspForm.md)

## Sources

- David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
  9 July 2026. VI.2.1, printed pp. 137–138 (PDF pp. 143–144), identifies supercuspidality
  of a smooth representation with compact support of matrix coefficients modulo the center.
  The Lean proof invokes the Library's determinant-unit compactness theorem for admissible
  representations with vanishing proper Jacquet quotients.
  III.2.9, printed pp. 78–79 (PDF pp. 84–85),
  identifies the dual of the Jacquet quotient with invariant linear forms and
  characterizes the kernel by averaging over compact subgroups when the acting group is
  their filtered union. The Lean proof uses the quotient's
  universal property directly for the invariant scalar integral on \(U\).
  Literature ID `renard-2026-representations-groupes-reductifs-padiques`.
  SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

- Guy Henniart and Bertrand Lemaire, *Changement de base et induction automorphe pour
  \(GL_n\) en caractéristique non nulle* (2011), II.6.3–II.6.4, printed pp. 119–121
  (PDF pp. 127–129). These sections use matrix coefficients of cuspidal representations to
  construct test functions at an auxiliary place. The determinant window is the one in
  `SupercuspidalCoefficientEllipticMatchingStatement`.
  Literature ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
  [Elliptic matching statement](SupercuspidalCoefficientEllipticMatchingStatement.md)
