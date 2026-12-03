# Hausdorff arithmetic quotients of the Harris domain

The multiplier-one part of `harrisKInfinity` is `harrisUnitaryCompact` in
the norm-one group. Its matrices commute with the signature matrix at the
distinguished place. This commutation makes the signature adjoint agree
with conjugate transpose on those matrices. The other places already
have the definite adjoint. The proof realizes `harrisUnitaryCompact` as
the continuous image of the closed block commutation locus in a product
of compact ordinary unitary groups.

`t2Space_harrisArithmeticQuotient` uses the full Harris domain
`G(ℝ) / K∞`. A closed subgroup of `G(ℝ)` whose absolute multiplier is
one acts on this domain. The homomorphism `harrisNormalizeMultiplier`
divides a real representative by the central scalar `√|ν|`. The resulting
multiplier has absolute value one. This leaves the domain class fixed, fixes every element of
the acting subgroup, and turns a change of representative by `K∞` into
a change by its compact multiplier-one subgroup. The equality relation
on pairs of representatives is therefore a compact-factor projection
of a closed preimage of the acting subgroup. The quotient map is open,
so closedness of this relation gives Hausdorff separation.

Harris and Taylor describe the complex-structure stabilizer and its
compactness modulo the center in *The Geometry and Cohomology of Some
Simple Shimura Varieties*, §III.1, printed pp. 91–92 (PDF pp. 99–100).
The separation proof uses the Library's centralizer of the corrected
homomorphism, the concrete Harris matrices and the split real scalar.
It supplies the separation
step for arithmetic charts of the type in J. S. Milne, *Introduction
to Shimura Varieties*, §5, Lemma 5.13, printed pp. 306–307 (PDF pp. 318–319).

- Literature ID `harris-taylor-2001-geometry-cohomology-simple-shimura`,
  SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
- Literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
  SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
