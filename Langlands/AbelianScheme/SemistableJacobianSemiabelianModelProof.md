# Semiabelian group model of a semistable Jacobian

`Langlands.AbelianScheme.semistableJacobianSemiabelianModel` proves
`Langlands.AbelianScheme.SemistableJacobianSemiabelianModelStatement` in
every universe `u`. [Statement](SemistableJacobianSemiabelianModelStatement.md)

The proof applies `semistableJacobianSemiabelianModelReduction` to four
theorems. For a semistable model `x : X ⟶ Spec V` over a discrete
valuation ring, `semistablePicardZeroModel` gives a smooth, separated,
quasi-compact commutative group scheme `G` whose pullback to each field
is the Picard identity component of the corresponding fibre of `x`.
Over the fraction field, `curvePicardZeroAlbanese` gives an isomorphism
of commutative group schemes from the supplied Albanese `J` to that
pullback of `G`. [Reduction](SemistableJacobianSemiabelianModelReduction.md)

Over the algebraic closure of the residue field,
`semistableCurveGeometricFibre` gives semistability of the geometric
special fibre of `x`. The fibre is proper by base change. The Picard
model theorem identifies the group fibre there as a Picard identity
component, and `semistablePicardZeroSemiabelian` supplies its identity
component with a smooth surjective homomorphism to an abelian variety
whose kernel is a split torus. This gives
`G.HasGeometricSemiabelianReduction`.
[Geometric fibre](SemistableCurveGeometricFibreProof.md)
[Semiabelian presentation](SemistablePicardZeroSemiabelianProof.md)

The assembly follows the Jacobian argument in Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §7.4 after Theorem 1 (printed p. 181),
using the Picard group model of §9.4, Theorem 1 (printed p. 259) and
the normalization sequence of §9.2, Example 8 (printed pp. 246–247).
The generic-fibre comparison uses Milne, *Jacobian Varieties*,
Proposition 6.4 and Remark 6.5 (2021 author revision, pp. 20–21).
