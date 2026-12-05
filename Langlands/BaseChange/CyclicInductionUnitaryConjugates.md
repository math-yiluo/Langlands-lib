# Galois conjugates of a unitary supercuspidal representation

The module `Langlands.BaseChange.CyclicInductionUnitaryConjugates` collects the facts about
Galois conjugates, invariant forms and real determinant powers used to build matching cusp
forms for cyclic automorphic induction
(`Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingReduction`).

Throughout, `E/F` is a field extension, `σ` an `F`-automorphism of `E` generating a cyclic
group of order `d` (`IsCyclicAlgebra σ d`), and `P ∘ σ^i` denotes the pullback
`P.comp (entrywiseAut (σ ^ i) m).toMonoidHom` of a representation `P` of `GL_m(E)` along the
entrywise action of `σ^i`.

## Galois conjugates

- `comp_entrywiseAut_one_eq`: `P ∘ 1 = P`.
- `nonempty_equiv_comp_entrywiseAut_pow_iff`: if `P` is isomorphic to none of `P ∘ σ^k` for
  `0 < k < d`, then `P ≅ P ∘ σ^i` holds exactly when `d` divides `i`. The direction `d ∣ i ⇒`
  uses `σ^d = 1`; conversely `σ^i = σ^(i mod d)`, and `i mod d ≠ 0` is excluded by the
  hypothesis.
- `conjugates_pairwise_isEmpty_equiv`: under the same hypothesis the conjugates `P ∘ σ^i`,
  `i < d`, are pairwise inequivalent. This is `sigmaConjugates_pairwise_inequivalent`
  (`Langlands.BaseChange.SigmaOrbitConjugates`) applied to the previous criterion.
- `entrywiseAut_scalar_algebraMap`: the entrywise action fixes scalar matrices with entries in
  `F`.

## Invariant forms and coefficients

An `InvariantPositiveForm ρ` is a `ρ`-invariant positive definite Hermitian form `b`, linear
in the second variable.

- `invariantPositiveFormComp` (with the simp lemma `invariantPositiveFormComp_inner`): the
  same form is invariant for every pullback `ρ ∘ f` along a monoid homomorphism `f`.
- `InvariantPositiveForm.star_inner_self`: `b(u, u)` is real.
- `InvariantPositiveForm.inner_self_ne_zero`: `b(u, u) ≠ 0` for `u ≠ 0`.
- `InvariantPositiveForm.toSmoothDual_smul_inv_apply`: for a smooth `ρ`, the inverse
  coefficient `g ↦ α b(x, ρ(g⁻¹) y)` is the complex conjugate of the coefficient
  `g ↦ ᾱ b(y, ρ(g) x)`. This follows from invariance, `b(x, ρ(g⁻¹) y) = b(ρ(g) x, y)`, and
  Hermitian symmetry. It converts between the conjugate coefficients in the orbital-integral
  formula of `Langlands.BaseChange.KappaWindowedCoefficientOrbital` and the inverse
  coefficients in the trace and cusp-form lemmas.

## Square-integrability

`isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal`: over a nonarchimedean local field
`E` of characteristic zero, an irreducible, unitarizable, supercuspidal representation of
`GL_n(E)`, `0 < n`, is square-integrable modulo the centre
(`JacquetLanglands.IsSquareIntegrable`). The proof realizes `E` as a `p`-adic field with
`CharZeroLocalField.padicField` and `CharZeroLocalField.topologicalData` and applies
`Classification.unitarizableSupercuspidal_isSquareIntegrable`, as in
`exists_isSquareIntegrable_realPowerTwist`
(`Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction`).

## Real powers of the determinant

Let `E/F` be a finite extension of nonarchimedean local fields, `b` an `F`-basis of `E`
indexed by `Fin d`, and `ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)` restriction of
scalars.

- `realPowerCharacter_determinantNorm_restrictionEmbedding`: `|det ι(h)|_F^t = |det h|_E^t`
  for all real `t`, with the residue-normalized absolute values. Indeed
  `det ι(h) = N_{E/F}(det h)` (`determinant_restrictionEmbedding`) and
  `|N_{E/F}(x)|_F = |x|_E` (`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`).
- `isLocallyConstant_realPowerCharacter_normalizedAbsUnits`: `x ↦ |x|^t` is locally constant
  on `F^×`: the kernel of the normalized absolute value on `F^×` is open, hence so is the
  kernel of the character `x ↦ |x|^t`, and a character with open kernel is locally constant.

With them, multiplying the test functions on `GL_{md}(F)` and on `GL_m(E)` by these real
powers of `|det|` keeps the functions locally constant and the two weights equal at matching
points `ι(h)` and `h`.
