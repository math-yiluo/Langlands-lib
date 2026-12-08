# The full archimedean group fixes the enveloping center

The module proves that conjugation by every element `g` of the archimedean group
`GL_n(K ⊗ ℝ)` is the identity on the center of the universal enveloping algebra of its
complexified Lie algebra: `envelopingConjugation_centerInclusion` states
`Ad(g) z = z` for each central `z`, and `centerConjugation_eq_refl` states that the induced
algebra automorphism of the center is the identity. The proposition
`ArchimedeanCenterConjugationTrivialStatement` states the latter for every number field `K` and
every `n`; the theorem `archimedeanCenterConjugationTrivial` proves it.

This is the classical fact that the adjoint action fixes the center of the enveloping algebra.
For `n > 0` the group `GL_n(K ⊗ ℝ)` is disconnected when `K` has a real place (for `n = 0` it
has a single element), so the usual argument by the derivative of `Ad` (which only reaches the
identity component) does not suffice. The open kernel of the conjugation action on the center
supplies a neighbourhood of the identity on which the action fixes the center. The adjoint action
itself does not extend polynomially to all matrices: for `K = ℚ` and `n = 2`, conjugating
`E₂₁` by `diag(t, 1)` gives `t⁻¹ E₂₁`, which has a pole at `t = 0`. Instead, for each fixed
enveloping element and each scalar test (a complex linear form applied to its adjoint orbit),
multiplying by a sufficiently high power of the regular characteristic coefficient `c₀` gives a
real-analytic function on all matrices, and the identity theorem for analytic functions applies
there.

## Proof as implemented

Let `M` be the real algebra of archimedean matrices and `d` its real dimension.

1. *Cayley–Hamilton for the regular representation.* `regularMatrix` is left multiplication of
   `M` on itself, written in the chosen real basis `Module.finBasis ℝ M`. Its characteristic polynomial has
   coefficients `regularCharpolyCoeff A i`, real polynomial functions of `A`
   (`analyticOnNhd_regularCharpolyCoeff`). Cayley–Hamilton (`aeval_regularCharpoly`) gives
   `A * regularAdjugate A = c₀(A) • 1` (`mul_regularAdjugate`), where `regularAdjugate A` is
   minus the sum of the higher coefficients times powers of `A`, and
   `c₀(A) = regularCharpolyCoeff A 0` is nonzero when `A` is a unit, being up to sign the
   determinant of the regular matrix
   (`regularCharpolyCoeff_zero_ne_zero`). Hence `u⁻¹ = c₀(u)⁻¹ • regularAdjugate u`
   (`units_inv_val_eq`), and `regularAdjugate` is a polynomial, hence analytic, map `M → M`
   (`analyticOnNhd_regularAdjugate`).
2. *Polynomial orbits.* `HasPolynomialConjugationOrbit a` says: for every complex linear form
   `ℓ` on the enveloping algebra there is `k` such that for all `k' ≥ k`, the function
   `g ↦ c₀(g)^{k'} ℓ(Ad(g) a)` is the restriction to the archimedean group of a real-analytic
   function on all of `M`. The class contains `1` and is closed under sums and scalar multiples.
   For a generator `ι(z ⊗ X)`, the conjugate `g X g⁻¹ = c₀(g)⁻¹ • g X adj(g)`
   (`realLieAlgebraToMatrix_realLieConjugation_eq`) is expanded in the same chosen basis `Module.finBasis ℝ M`; each
   coordinate is analytic in `g`, and one extra power of `c₀(g)` clears the inverse
   (`HasPolynomialConjugationOrbit.generator_mul`). Induction over the enveloping algebra
   (`Langlands.Archimedean.InfinitesimalCharacter.envInduction`) then shows every element has a
   polynomial orbit (`hasPolynomialConjugationOrbit`).
3. *Identity theorem.* For central `a` and a linear form `ℓ`, choose the analytic `Q` with
   `Q(g) = c₀(g)^k ℓ(Ad(g) a)` on units and set `P(A) = Q(A) - c₀(A)^k ℓ(a)`. The kernel of the
   center-conjugation homomorphism is open (`isOpen_ker_centerConjugationHom`, module
   `ArchimedeanCenterConjugationKernel`); its image in `M` is an open neighbourhood of `1` on
   which `P` vanishes. Since `M` is connected, the identity theorem
   (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) gives `P = 0` on `M`.
   Evaluating at an arbitrary `g` and cancelling `c₀(g)^k ≠ 0` gives `ℓ(Ad(g) a) = ℓ(a)`; since
   linear forms separate points, `Ad(g) a = a`.
