# The dual coefficient representation gives an eligible compact-complement type

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple Shimura
varieties*, p. 657, specifies the archimedean packet of \(G(\mathbb R)\) by the central and
infinitesimal characters of the contragredient of the coefficient representation \(\xi\). The
module `HarrisKottwitzMatrixEligibleType` proves `HarrisMatrixEligibleTypeExistenceStatement`:
a finite-dimensional representation of the signature unitary group \(U\) with the right
continuity, differential, central character and place-wise infinitesimal characters yields an
eligible compact-complement type (`IsHarrisMatrixEligibleType`). This module applies that result
to the contragredient of the coefficient representation, transported to \(U\) through the
norm-one matrix chart.

Notation: \(G\) is the real points `AlgebraInvolution.Points σ ℝ` of the similitude group of the
involution `σ = D.rationalInvolution`; \(G_1\) is the norm-one subgroup `normOne σ`; \(U\) is
`HarrisUnitaryGroup n I d` with \(I\) the real places of \(E\) and \(d\) the distinguished
place; `chart hr` is `harrisNormOneMatrixChart D C hr`, a homeomorphic group isomorphism
\(G_1\cong U\) under the rank hypothesis `hr : 3 ≤ n ∨ ∃ i, i ≠ d`. The coefficient
representation is \(\xi\) = `D.coefficientRepresentation ρ` on \(\mathbb C\otimes_L W\) for an
algebraic representation \(\rho\) of `σ.baseChange L` on an \(L\)-vector space \(W\);
`D.coefficientLie ρ` is its Lie action. Write

- `coeff` for `(coefficientDualLie D ρ).comp (normOneLieInclusion D C)`, the negative-transpose
  action on \((\mathbb C\otimes_L W)^\vee\) restricted to the norm-one Lie algebra;
- `χₘ hr χ⁻¹` for `harrisNormOneMatrixCentralCharacter D C hr χ⁻¹`, the restriction of the
  inverse of a central character \(\chi\) of \(G\) to the centre of \(U\) through the chart.

## Statement

`HarrisCoefficientEligibleTypeStatement D C ρ`, for finite-dimensional \(W\): for every `hr`
and every character \(\chi\) of the centre of \(G\), if \(\rho\) is irreducible over
\(\mathbb C\) (`IsIrreducibleCoefficient D ρ`) and the centre of \(G\) acts on
\(\mathbb C\otimes_L W\) through \(\chi\) (`HasCentralCharacter σ (D.coefficientRepresentation ρ)
χ`), then there are \(m\), a monoid homomorphism \(\tau\) from the compact complement
`harrisMatrixCompactComplement n d` to \(M_m(\mathbb C)\) and a Lie algebra homomorphism
\(d\tau\) from `HarrisUnitaryLieAlgebra n I` to \(M_m(\mathbb C)\) with
`IsHarrisMatrixEligibleType n d (χₘ hr χ⁻¹) coeff τ dτ`. The theorem
`harrisCoefficientEligibleType` proves it.

## The transported dual representation

`harrisCoefficientDualMatrixRepresentation D C ρ hr` is the representation of \(U\) on
\((\mathbb C\otimes_L W)^\vee\) given by `Representation.dual` of \(\xi\) composed with
\(U\to G_1\subseteq G\) (the inverse chart): by
`harrisCoefficientDualMatrixRepresentation_apply`, \(g\) sends a linear form \(f\) to
\(w\mapsto f(\xi(\mathrm{chart}^{-1}(g)^{-1})w)\).

## Proof

The proof applies `harrisMatrixEligibleTypeExistence_statement` to this representation, with
differential `coeff` and central character `χₘ hr χ⁻¹`. The five hypotheses are separate
theorems:

1. **Nonzero.** `nontrivial_coefficient_of_isIrreducibleCoefficient`: an irreducible
   representation has a simple lattice of subrepresentations, so \(\bot\neq\top\); if
   \(\mathbb C\otimes_L W\) were zero, all its submodules, hence all subrepresentations,
   would coincide. `nontrivial_coefficientDual_of_isIrreducibleCoefficient` passes to the dual.
2. **Continuity.** `continuous_coefficientRepresentation_apply`: \(g\mapsto f(\xi(g)w)\) is
   continuous on \(G\), since \(\xi\) is the action of \(\rho\) along the continuous maps
   \(G=\mathbf G(\mathbb R)\to\mathbf G(\mathbb C)\to\) the points of `σ.baseChange L` over
   \(\mathbb C\) (`ρ.continuous_act`), and linear forms are continuous for the module
   topology. `continuous_harrisCoefficientDualMatrixRepresentation` writes a linear form
   \(\ell\) on the dual as evaluation at \(w=\mathrm{ev}^{-1}(\ell)\) and composes with
   \(g\mapsto\mathrm{chart}^{-1}(g)^{-1}=\mathrm{chart}^{-1}(g^{-1})\).
3. **Differential.** `realElement_harrisNormOneMatrixChart_symm` identifies the real element of
   \(\mathrm{chart}^{-1}(g)\) with the image of the matrix of \(g\) under the inverse of the
   real matrix chart `D.realMatrixEquiv C`. `unitaryTangent_harrisNormOneMatrixChart`: for a
   curve \(\gamma\) of \(U\) tangent to \(X\) (`IsHarrisUnitaryTangent`), \(X\) lies in the
   skew Lie model (`mem_harrisUnitaryLieModel_iff`), so `harrisUnitaryLieInclusion n I X` lies
   in the real form `harrisRealForm n I d`; the image of the real form under the Lie chart
   (`complexLieChartEquiv_image_realForm`) gives \(X'\) in the real similitude Lie algebra with
   `normOneLieInclusion D C X = 1 ⊗ X'`, zero multiplier differential, and every real-linear
   image of the real element of \(\mathrm{chart}^{-1}(\gamma(t))\) has derivative the image
   of \(X'\) at \(0\).
   `hasDerivAt_coefficientRepresentation_harrisNormOneMatrixChart_inv` then differentiates
   \(t\mapsto\varphi(\xi(\mathrm{chart}^{-1}(\gamma(t))^{-1})w)\): since the multiplier is
   \(1\) on \(G_1\) (`normOne_eq_multiplierKer`), the inverse of a point \(g\) of \(G_1\) has
   real element \(\tau(g)\) for the involution \(\tau\), and \(\tau(X')=-X'\); so the inverse
   curve has tangent \(-X'\) with zero multiplier differential, and the coordinate jet of the
   coefficient representation (`coefficientCoordinateJet_of_hasDerivAt`,
   `hasDerivAt_pair_coefficientRepresentation`) gives the derivative
   \(-\varphi(\mathrm{d}\xi(1\otimes X')w)\). `hasDerivAt_harrisCoefficientDualMatrixRepresentation`
   rewrites this, after evaluating at \(w=\mathrm{ev}^{-1}(\ell)\), as
   \(\ell(\mathrm{coeff}(X)v)\), the negative transpose.
4. **Central character.** `harrisCoefficientDualMatrixRepresentation_center`: a central \(z\)
   of \(U\) corresponds through `harrisNormOneMatrixCenterEquiv` to a central point \(z_G\) of
   \(G\) in \(G_1\); \(z\) acts on \(f\) by \(f\circ\xi(z_G^{-1})=\chi(z_G)^{-1}f\), and
   \(\chi(z_G)^{-1}\) is `χₘ hr χ⁻¹ z`.
5. **Place-wise infinitesimal characters.** `hasCommonInfinitesimalCharacter_coefficientDual_normOne`:
   for irreducible \(\rho\), every element of the centre of the enveloping algebra of the
   complexified similitude Lie algebra acts on \(\mathbb C\otimes_L W\) by a scalar
   (`CentralSimpleUnitaryData.coefficientLie_central_scalar`), applied to its principal
   transpose (`envelopingTranspose_mem_center`); `lift_linearDualLie_eq_smul_one` gives the
   same scalar on the dual, and `harrisNormOneInfinitesimalCharacter` restricts to the norm-one
   Lie algebra. `exists_lift_coefficientDual_harrisMatrixPlace_eq_smul` then gives, at every
   place \(i\) (the distinguished place included), a scalar action of the centre of the
   enveloping algebra of \(\mathfrak{gl}_n(\mathbb C)\) through `coeff` composed with
   `harrisMatrixPlaceLie n I i` (`hasCommonInfinitesimalCharacter_harrisMatrixPlace`).

## Sources

- R. E. Kottwitz, *On the \(\lambda\)-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), Section 1, p. 657: the packet at infinity is cut out by
  the central and infinitesimal characters of the contragredient of the coefficient
  representation. The transport to the signature unitary group and the verification of the
  hypotheses are derived in this module.
