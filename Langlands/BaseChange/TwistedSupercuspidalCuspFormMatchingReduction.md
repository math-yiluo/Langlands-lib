# Matching cusp forms from supercuspidal descent and elliptic matching

`TwistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatchingStatement` in
`Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction` is the implication

```lean
SigmaStableSupercuspidalDescentStatement.{u, v, uV, uW} →
  SupercuspidalCoefficientEllipticMatchingStatement.{u, v, uV, uW} →
  TwistedSupercuspidalCuspFormMatchingStatement.{u, v, uW}
```

The declaration `twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching` proves it
at all four universe parameters. Here `uV` is the universe of the space of the descended
representation of `GL_n(F)`. The two premises come from their namesake modules.

1. `SigmaStableSupercuspidalDescentStatement` gives an irreducible supercuspidal `π` of
   `GL_n(F)` whose σ-lift is the given σ-stable irreducible supercuspidal `τ` of `GL_n(E)`,
   with the given intertwiner and a scalar in the distributional identity `IsSigmaLift`.
2. `SupercuspidalCoefficientEllipticMatchingStatement` assumes
   `Θ_τ^{A⁻¹}(δ⁻¹) = c Θ_π(γ⁻¹)` with `c ≠ 0` at the associated pairs `(δ, γ)` with `γ`
   regular elliptic. It gives cusp forms `φ` and `f` that concord at those pairs, with `f`
   pointwise zero at regular elliptic non-norms and `tr(τ(φ) ∘ A) ≠ 0`.

## Auxiliary lemmas

- `IsCyclicAlgebra.symm`: `σ⁻¹` generates the same cyclic algebra (`orderOf σ⁻¹ = orderOf σ`;
  an element fixed by `σ⁻¹` is fixed by `σ`).
- `mul_entrywiseAut_cyclicNorm`: `δ · N_k(δ)^σ = N_{k+1}(δ)` for the twisted norms
  `N_k(δ) = δ δ^σ ⋯ δ^{σ^{k-1}}` (`cyclicNorm`).
- `entrywiseAut_pow_cyclicNorm_symm_inv`: `(N_{σ⁻¹,k}(δ⁻¹))^{σ^k} = (N_{σ,k}(δ)^σ)⁻¹`, by
  induction on `k`.
- `cyclicNorm_symm_inv`: for `σ^l = 1`, `N_{σ⁻¹}(δ⁻¹) = δ⁻¹ N_σ(δ)⁻¹ δ`.
- `IsNormAssociated.symm_inv`: if `δ` and `γ` are associated for `σ` (`N_σ(δ)` conjugate in
  `GL_n(E)` to `γ`), then `δ⁻¹` and `γ⁻¹` are associated for `σ⁻¹`.
- `squarefree_mirror` and `isRegularSemisimple_inv`: in characteristic zero the inverse of a
  regular semisimple `γ` is regular semisimple; the characteristic polynomial of `γ⁻¹` is a unit
  times the reverse of that of `γ` (`Matrix.charpoly_inv`, `Matrix.reverse_charpoly`), and the
  mirror of a squarefree polynomial over a field is squarefree.
- `IsNormAssociated.charpoly_eq`, `IsNormAssociated.isRegularElliptic_iff`: two elements of
  `GL_n(F)` associated with the same `δ` are conjugate in `GL_n(E)`, hence have the same
  characteristic polynomial (`charpoly_conj`, module `Langlands.BaseChange.LeviClassSystem`, and
  injectivity of `F[X] → E[X]`), and are regular elliptic together.
- `IsNorm.of_conj`: being a norm is invariant under conjugation.

## Proof

Let `F`, `E`, `σ`, `l`, `n`, `τ`, `A`, `μF`, `μE` be as in
`TwistedSupercuspidalCuspFormMatchingStatement`.

1. *Inverse generator and inverse intertwiner.* `A⁻¹` satisfies
   `A⁻¹ τ(g) = τ(g^{σ⁻¹}) A⁻¹`, since `A τ(g^{σ⁻¹}) = τ(g) A`; it is packaged as
   `A' : SigmaIntertwiner σ⁻¹ n τ` (`LinearEquiv.isIntertwining_symm_isIntertwining`).
2. *Descent and character identity.* Descent for `σ⁻¹` (`IsCyclicAlgebra.symm`) with `A'`
   gives `π` and `c` with `IsSigmaLift σ⁻¹ l π _ τ _ A' c`. The forward implication
   `sigmaLiftCharacterIdentityForward` gives `c ≠ 0` and, at every pair `(δ', γ')` associated
   for `σ⁻¹` with `γ'` regular semisimple, a value `a` of the character of `π` at `γ'` such
   that `c * a` is the value at `δ'` of `φ ↦ tr(τ(φ) ∘ A⁻¹)`.
   The forward implication uses the following Library results.

   - `twistedCharacterRegularValues` in degree one for `π` and in degree `l` for `τ`
     ([TwistedCharacterRegularValues](TwistedCharacterRegularValues.md)).
   - `regularTransfer` ([RegularTransfer](RegularTransfer.md)).
   - `concordantIntegralEquality_of_integrable concordantIntegrableIntegralEquality` for
     equality of the integrals of concordant Schwartz–Bruhat functions. The first theorem
     uses integrability of Schwartz–Bruhat functions to specialize the comparison. The
     second supplies the comparison from the ordinary and twisted Weyl formulas.
     ([Reduction](SigmaLiftCharacterIdentity/Reduction.md),
     [SigmaDiscreteEllipticNonvanishingReduction](SigmaDiscreteEllipticNonvanishingReduction.md)).
   - `SigmaLiftCharacterIdentity.sigmaRegularOpen_of_cyclicNormLemma cyclicNormLemma` for
     openness of the σ-regular locus.
     ([RegularOpen](SigmaLiftCharacterIdentity/RegularOpen.md), [CyclicNormLemma](CyclicNormLemma.md)).
3. *The hypothesis of the elliptic matching.* For `(δ, γ)` associated for `σ` with `γ` regular
   elliptic, `(δ⁻¹, γ⁻¹)` is associated for `σ⁻¹` (`IsNormAssociated.symm_inv`) and `γ⁻¹` is
   regular semisimple (`isRegularSemisimple_inv`); step 2 at `(δ⁻¹, γ⁻¹)` is the required
   identity `Θ_τ^{A⁻¹}(δ⁻¹) = c Θ_π(γ⁻¹)`. The elliptic matching gives `φ` and `f` with vanishing
   constant terms, `f = 0` at the regular elliptic non-norms, concordance at the elliptic
   associated pairs and `tr(τ(φ) ∘ A) ≠ 0`.
4. *Concordance* (`AreConcordant`, HL I.2.5) has two clauses.
   - *Vanishing off norms* (`VanishesOffNorms`): at a regular semisimple non-norm `γ`, if `γ`
     is regular elliptic then so is every conjugate `x⁻¹ γ x` (`isRegularElliptic_conj_iff`,
     module `Langlands.BaseChange.EllipticLocusClopen`), and no conjugate is a norm
     (`IsNorm.of_conj`), so the integrand `x ↦ f(x⁻¹ γ x)` of the orbital integral is identically
     `0`. The non-elliptic case follows from `cuspFormOrbitalVanishing`.
   - *Concordance at associated regular pairs* follows from step 3 on the elliptic locus.
     Off that locus `δ` is σ-regular by its association with `γ`. Any regular elliptic `γ'`
     associated with `δ` would make `γ` regular elliptic by `IsNormAssociated.isRegularElliptic_iff`.
     Thus `cuspFormSigmaOrbitalVanishing` applies to `δ` and `cuspFormOrbitalVanishing`
     applies to `γ`, giving equality of the two zero orbital integrals for the supplied
     compatible quotient measures.
     ([CuspFormSigmaOrbitalVanishing](CuspFormSigmaOrbitalVanishing.md),
     [CuspFormOrbitalVanishing](CuspFormOrbitalVanishing.md)).

`TwistedSupercuspidalCuspFormMatchingReductionStatement` also gives the implication with
the additional premises `CuspFormOrbitalVanishingStatement`,
`CuspFormSigmaOrbitalVanishingStatement` and `SigmaLiftCharacterIdentityStatement`.
Its proof `twistedSupercuspidalCuspFormMatchingReduction` applies the two-premise theorem.

## Sources

- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), file
  `/home/taskhub/central-library/Henniart-Lemaire--Changement de base et induction automorphe pour GLn en caracteristique non nulle--2011.pdf`
  (PDF page = printed page + 8). I.2.2, printed p. 12, defines association of elements.
  I.2.5, printed pp. 17–18, defines associated measures and concordance. II.2.7–II.2.9,
  printed pp. 66–70, gives the σ-lift and the character identity, whose forward direction
  is used above.
  ([Forward](SigmaLiftCharacterIdentity/Forward.md)).
- In the same work, II.4.5 (1), printed pp. 86–88, gives the descent formula underlying
  vanishing of the orbital integrals of cusp forms off the elliptic set. II.4.6 (2) and
  the remark of II.4.12, printed pp. 88 and 97, give the descent and the cuspidality
  criterion used in the first premise. II.4.10, Lemme 2, printed p. 94 (PDF p. 102),
  gives the ordinary spectral expansion for an elliptic test function with the prescribed
  central-character transformation law. Each term pairs the trace of the test function
  with the character of the contragredient.

## Derived content

This implication combines the descent and elliptic matching with the forward character
identity and orbital vanishing off the elliptic set. It yields local cusp forms with
concordant orbital integrals and nonzero twisted trace.

The auxiliary-place conditions of II.6.3–II.6.4, printed pp. 119–121, motivate the local
construction. The ordinary auxiliary factor must vanish outside the regular elliptic
locus and be a linear combination of coefficients of smooth irreducible cuspidal
representations. The twisted auxiliary factor must vanish outside the σ-regular
σ-elliptic locus and be a linear combination of coefficients of smooth irreducible
σ-stable cuspidal representations.

II.6.6, printed pp. 122–123, compares concordant product functions satisfying all the
conditions of II.6.3–II.6.4, including the central-character transformation laws and
the prescribed local factors at almost all unramified places. It uses associated Haar
measures on the centralizers that give the maximal compact subgroups volume one at
almost all places. The ordinary and twisted auxiliary places may differ.
