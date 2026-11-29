# Schur orthogonality on the determinant window

`Langlands.BaseChange.supercuspidalWindowSchurOrthogonality` proves
`SupercuspidalWindowSchurOrthogonalityStatement.{u, v, uW}`.
For a windowed inverse coefficient built from `w` and `ℓ`, its integrated
action sends `x` to `(d * ℓ x) • w`. The scalar `d` is nonzero and is common
to all such coefficients for the given representation and Haar measure.

## Norm order and quotient measure

For `g ∈ GL_n(E)`, write `o(g) = ord_F(N_{E/F}(det g))`. In Lean, `orderOfNorm`
composes `Plancherel.fieldOrderUnits` (`Langlands.Representation.Plancherel.LocalFieldUnits`)
with `Units.map` applied to the algebra norm. Its local constancy follows from
`Plancherel.fieldOrderUnits_isLocallyConstant`
(`Langlands.Representation.Plancherel.FieldUnitsTopologyProof`) and
`continuous_algebraNorm_of_isModuleTopology` (`Langlands.BaseChange.DeterminantWindow`).
Composing with the continuous determinant gives local constancy of `o`.
Let `z` be the scalar matrix given by the image in `E` of a uniformizer of `F`.
Mathlib's `Algebra.norm_algebraMap` and `Matrix.GeneralLinearGroup.det_scalar`
compute `o(z) = m = n [E : F]`, using `LocalFieldData.ord_uniformizer` in
`Langlands.LocalField.LocalFieldArithmetic`. The scalar belongs to the center by
`GeneralLinear.scalarToCenter` in `Langlands.Group.GL.Basic`.

For `A = Subgroup.zpowers z`, the window `S = {g | 0 ≤ o(g) < m}` is homeomorphic
to `Q = GL_n(E) ⧸ A` by `scalarOrderWindowHomeomorph`. Its indicator `S.indicator 1`
equals `determinantWindow F m`. `scalarOrderWindowQuotientMeasure_isHaar` makes
`ν = p_*(μ.restrict S)` a two-sided Haar measure, where `p` is the quotient
map. Both results are in `Langlands.BaseChange.ScalarOrderWindowQuotient`.
The ambient measure is right invariant by
`RankinSelberg.generalLinearHaarRightInvariant`
(`Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity`) and
Mathlib's `Measure.isMulLeftInvariant_eq_smul`. The existing topology lemmas
in `Langlands.BaseChange.TwistedCharacter` and
`Langlands.Group.GL.LocalFieldTopology` supply the Hausdorff, locally compact,
totally disconnected, and second countable structure on `GL_n(E)`. The quotient
inherits these properties through its topology and the homeomorphism with `S`.
Mathlib's `Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure` gives
regularity of `ν`.

## Descent and compact support

By `admissibleSchur_centralCharacter` (`Langlands.Representation.Smooth.Schur.Proof`),
`τ(z)` acts by a nonzero scalar `c`. Mathlib's `IsAlgClosed.exists_pow_nat_eq`
gives an `m`-th root `a` of `c⁻¹`, and `χ(g) = a ^ o(g)` has open kernel by
local constancy of `o`. The twist `χτ` is trivial on `A` and descends along
`QuotientGroup.lift` to a representation `ρ`. `isSmooth_twist_iff` and
`isIrreducible_twist_iff` (`Langlands.Representation.Twist.SmoothProof` and
`Langlands.Representation.Twist.SubquotientProof`) give smoothness and
irreducibility of the twist. The quotient map detects open stabilizers by
`isSmoothVector_iff_isOpen_stabilizer`
(`Langlands.Representation.Smooth.Transfer.StabilizerProof`) and Mathlib's
`QuotientGroup.isOpenQuotientMap_mk`. Irreducibility descends by
`CuspidalSupport.isIrreducible_comp_iff`
(`Langlands.Representation.CuspidalSupport.AssociationReduction`). The same
stabilizer test on the dual and `smoothContragredientTwistEquiv`
(`Langlands.Representation.Twist.SmoothPartDefinitions`) identify the smooth
linear forms on `ρ` and `τ` as linear forms on the common carrier.

The order of the norm on `Eˣ` is a nonzero integer multiple of `ord_E`.
The local field structure on `E` with the supplied topology comes from
`LocalField.FiniteExtension.isLocalField_of_isModuleTopology`
(`Langlands.LocalField.FiniteExtensionModuleTopology`). The compactness lemma
`LocalFieldData.isCompact_normalizedAbs_eq_one_units`
(`Langlands.AllField.LocalField.SmoothCharacterNormProof`) applies to the order-zero
units using `LocalFieldData.ord_eq_zero_iff_normalizedAbs`
(`Langlands.AllField.Group.GL.UnramifiedCharacter`). Their image under the
norm order is finite by local constancy and discreteness. This image is trivial
since the powers of any element of the image lie in the same finite set and
`ℤ` is torsion-free. Dividing a unit by the power of the uniformizer of `E`
with its order reduces to the order-zero case. The multiple is nonzero because
the norm order of the image of the base uniformizer is `[E : F] > 0`.

Consequently only finitely many levels of `SupercuspidalCutoff.detOrd`, the
ordinary determinant order over `E`, meet `S`.
`SupercuspidalCutoff.hasCompactSupport_levelSet_coeff`
(`Langlands.BaseChange.SupercuspidalCutoffCoefficient`) gives compact support on
each such level using `AllField.GodementJacquet.hasCompactSupport_determinantUnit_coefficient`
from `Langlands.AllField.Representation.GodementJacquet.SupercuspidalCoefficientTests`.
Lift a point of `Q` to `S`. If an inverse coefficient of `ρ` is nonzero there,
the corresponding coefficient of `τ` at the lift is also nonzero. Its lift
lies in one of the compact supports just described. The image of their finite
union in `Q` bounds the support of the inverse coefficient of `ρ`.
The inversion homeomorphism gives compact support for the forward coefficients.

## Integrated action

The compact-coefficient orthogonality part of `compactFormalDegree`
(`Langlands.Representation.CompactCoefficient.CompactFormalDegreeProof`) applied
to `ρ` and `ν` supplies the nonzero scalar `d` and its integrated action identity.
Apply an arbitrary algebraic linear form `L` to compare this operator with
the integrated action of the windowed coefficient of `τ`.
`Hecke.integratedAction_dual` (`Langlands.Representation.Hecke.IntegratedAction`)
turns both evaluations into scalar integrals. The quotient integrand is locally
constant by the Schwartz–Bruhat condition and `matrixCoefficient_isLocallyConstant`
(`Langlands.Representation.MatrixCoefficient.LawsProof`).
Mathlib's `integral_map` and `integral_indicator` turn the integral for `ν`
into the integral for `μ` cut off by `S.indicator 1`. On the window the twist
factors `χ(g⁻¹)` and `χ(g)` multiply to one. Thus the two integral evaluations
agree for every `L`. Mathlib's `Module.forall_dual_apply_eq_zero_iff` gives the
equality of the resulting vectors.

## Sources

David Renard, *Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026, develops the formal-degree identity modulo the center in IV.3.3,
Lemma (i) and Remark (printed pp. 101–102, PDF pp. 107–108), and the compact support
modulo the center of supercuspidal coefficients in VI.2.1 (printed pp. 137–138,
PDF pp. 143–144). The Lean proof uses the compact-coefficient version of the
formal-degree identity from IV.1.4, Proposition (printed pp. 90–92, PDF pp. 96–98),
on the quotient by the powers of one scalar uniformizer. The retained edition
has source ID `renard-2026-representations-groupes-reductifs-padiques` and SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
