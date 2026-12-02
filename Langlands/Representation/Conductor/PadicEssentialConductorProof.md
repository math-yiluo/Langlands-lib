# The essential-vector and conductor theorems over p-adic fields: proof

Module `Langlands.Representation.Conductor.PadicEssentialConductorProof`, namespace
`Langlands.Conductor`.

`padicEssentialConductor` proves
`Langlands.Conductor.PadicEssentialConductorStatement.{uF, uV}`
([`PadicEssentialStatement`](PadicEssentialStatement.md)) exactly, with independent
universes `uF` (the field) and `uV` (the space of `π`) and no additional premises. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Statement proved

For every prime `p` and p-adic field `K`, over `K.Carrier` with its canonical topology,
valuation and local-field structure:

- `padicEssentialVector : PadicEssentialVectorStatement` — Jacquet 2012, Theorem 1 with
  the uniqueness clause after it (printed page 517): under Jacquet's normalizations, a
  nonzero Whittaker model of an irreducible admissible generic representation of
  `GL_(n+2)(K)` contains exactly one essential vector;
- `padicConductorExponent : PadicConductorExponentStatement` — JPSS 1981,
  Théorème (5.1)(i)–(iii) (printed page 211), in every rank `n + 1`: the epsilon factor of
  `π` against the trivial character of `GL_1` is `c q^(-ms)` with `m ∈ ℕ`, `m` is the
  newvector conductor of `π`, and the level-`m` fixed space is a line;
- `padicEssentialVectorLevel : PadicEssentialVectorLevelStatement` — JPSS 1981,
  Théorème (5.1)(ii), first clause: every essential vector is fixed by `K_(n+2)(m)`.

`padicEssentialConductor` is their conjunction. The module also proves
`padicEssentialVectorExistence p K : EssentialVectorExistenceAt K.Carrier`, the existence
half of Jacquet's Theorem 1 over `K`.

## Implemented proof

Each theorem fixes `p` and `K` and gives `K.Carrier` the three canonical structures, so
that its goal is the per-field proposition of
[`EssentialConductorFieldReduction`](EssentialConductorFieldReduction.md) at
`K.Carrier` (definitionally).

1. **Existence.** `padicSphericalLFactorGeneration p K` is
   `SphericalLFactorGenerationAt K.Carrier`
   ([`PadicSphericalLFactorGenerationProof`](PadicSphericalLFactorGenerationProof.md)).
   `essentialVectorExistenceAt_of_generationAt` turns it into
   `EssentialVectorExistenceAt K.Carrier` through the published
   `exists_isEssentialVector_of_jpss`
   ([`EssentialExistenceReduction`](EssentialExistenceReduction.md)). This is
   `padicEssentialVectorExistence`.
2. **Uniqueness.** `essentialVectorAt_of_existenceAt` with existence and
   `Langlands.Whittaker.mirabolicRestrictionInjectivity`
   ([`MirabolicRestrictionInjectivityProof`](../Whittaker/MirabolicRestrictionInjectivityProof.md))
   gives `padicEssentialVector`.
3. **Level of the essential vector.** `essentialVectorLevelAt_of_existenceAt` with
   existence, `mirabolicRestrictionInjectivity` and `essentialDualComparison`
   ([`EssentialDualComparisonProof`](EssentialDualComparisonProof.md), JPSS 1981 (5.3))
   gives `padicEssentialVectorLevel`.
4. **Conductor exponent.** `conductorExponentAt_of_existenceAt` with existence,
   `mirabolicRestrictionInjectivity`, `essentialDualComparison`,
   `conductorMinimalityStatement`
   ([`ConductorMinimalityProof`](ConductorMinimalityProof.md)) and
   `trivialCharacterEpsilon` ([`TrivialCharacterEpsilonProof`](TrivialCharacterEpsilonProof.md))
   gives `padicConductorExponent`.

The four published theorems `mirabolicRestrictionInjectivity`, `essentialDualComparison`,
`conductorMinimalityStatement` and `trivialCharacterEpsilon` hold over every
nonarchimedean local field. The only input specific to p-adic fields is
`padicSphericalLFactorGeneration`, which rests on the JPSS 1983 classification results
that the Library proves over p-adic fields.

In steps 3 and 4 the goals `EssentialVectorLevelAt K.Carrier` and
`ConductorExponentAt K.Carrier` begin with the instance binders
`[T2Space K.Carrier] [TotallyDisconnectedSpace K.Carrier] …`; the proof applies the
reductions with `@` so that these binders stay in the goal and are not synthesized.

## The general statements

`essentialConductorStatement_of_sphericalLFactorGeneration` proves, over every
nonarchimedean local field, that the general `SphericalLFactorGenerationStatement`
([`SphericalLFactorGenerationStatement`](SphericalLFactorGenerationStatement.md)) implies
the general `EssentialConductorStatement` ([`EssentialStatement`](EssentialStatement.md)).
It applies the published `essentialConductorStatement_of`
([`EssentialConductorReduction`](EssentialConductorReduction.md)) with existence from
`essentialVectorExistenceAt_of_generationAt` at every field and the four theorems above.
This module does not prove `SphericalLFactorGenerationStatement`.

## Source correspondence

- **Existence (Jacquet 2012).** The existence of the essential vector is Jacquet's
  corrected proof of Theorem 1 (sections 1–3, printed pages 517–523), as formalized by
  the published `exists_isEssentialVector_of_jpss`
  ([`EssentialExistenceReduction`](EssentialExistenceReduction.md)). Write `W(x)` for the
  spherical Whittaker function of the tuple `x` of nonzero Satake parameters, `Ψ(s, w, W(x))`
  for the corank-one integral, and `P` for the polynomial of the statement (see
  "Godement–Jacquet factors and JPSS pair factors" below).
  - Section 1 (printed pages 517–519) gives the convergence of `Ψ(s, w, W(x))` for
    `Re s ≫ 0` and Lemma 4 (printed page 519): for each fixed tuple `x` there are
    finitely many model vectors `W_j` and integers `n_j`, chosen for that tuple, with
    `∑_j q^(-n_j s) Ψ(s, W_j, W(x)) = ∏_i P(q^(-s) x_i)⁻¹`.
  - Section 2 (printed pages 519–523) multiplies the Laurent series of `Ψ` by
    `∏_i P(X X_i)`, shows with the JPSS 1983 functional equation that the product is a
    polynomial `Ξ(w; X X_1, …, X X_(n+1))`, and proves that the numerators `Ξ(w)` span an
    ideal `I` of the symmetric Laurent polynomials (Lemma 5).
  - Section 3 (printed page 523) fixes a tuple `x` and multiplies the identity of
    Lemma 4 by `∏_i P(X x_i)`, with `X = q^(-s)`. This gives the polynomial identity
    `∑_j X^(n_j) Ξ(W_j; X x_1, …, X x_(n+1)) = 1`, which holds even where the integrals
    themselves have poles. Evaluated at `X = 1`, it says that the values of the
    numerators `Ξ(W_j)` at `x` sum to `1`. So the polynomials of `I` have no common zero,
    and Hilbert's Nullstellensatz gives a model vector `w₀` with `Ξ(w₀) = 1`, that is,
    `Ψ(s, w₀, W(x)) = ∏_i P(q^(-s) x_i)⁻¹` for every tuple `x`.

  The clauses of `SphericalLFactorGenerationAt` are the inputs taken from the sources:
  convergence, the Laurent numerator at each `w` and `x` (the pointwise form of the
  polynomiality step of section 2; the uniformity in `x` is proved in
  `EssentialExistenceReduction`), and Lemma 4. The tuple dependence of Lemma 4 is kept:
  that clause is `∀ x, ∃ k W e a, …`, so the family and the exponents are chosen
  for each `x`. Jacquet's Theorem 1 asks only for the identity. The published
  `IsEssentialVector` also asks that the restriction of the vector to `diag(GL_(n+1), 1)`
  be right `GL_(n+1)(𝔒)`-invariant, the extra condition in the paragraph after Theorem 1
  (printed page 517). The Lean proof obtains it by averaging. The group `GL_(n+1)(F)`
  acts on the model by `k ↦ π(diag(k, 1))`. The compact average of `w₀` for this action over
  `GL_(n+1)(𝔒)`, a compact open subgroup of `GL_(n+1)(F)`
  (`exists_integralInvariant_degreeCoefficients_eq`), has this invariance. It also has
  the same Laurent degree coefficients as `w₀`, because `W(x)`, `|det|` and the quotient
  measure are right `GL_(n+1)(𝔒)`-invariant. So its numerator is still `1`, and it
  satisfies the identity. The existence argument of JPSS 1981, (4.1)–(4.4), which
  Jacquet 2012 corrects, is not used.
- **Uniqueness.** The paragraph after Theorem 1: a vector with the identity and the
  `GL_(n+1)(𝔒)`-invariance is determined by its restriction to the mirabolic subgroup,
  which is injective on the Whittaker model (Jacquet and Shalika).
- **JPSS 1981 (5.1).** Part (i) and the level of the essential vector follow (5.2)–(5.3)
  (printed pages 211–214): the comparison of the essential vector with the essential
  vector of the contragredient through the functional equation (`essentialDualComparison`),
  and invariance under the integral Jacquet mirabolic. Part (iii) and the dimension claim
  of (ii) come from `conductorMinimalityStatement` (end of the proof of (5.1), printed
  pages 213–214: a nonzero vector fixed at level `u` forces `m ≤ u`, and at `u = m` it
  satisfies the essential identity up to a scalar). Rank one is
  Tate's theory (JPSS (1.1)), by `GodementJacquet.localTateConductor`.

## Godement–Jacquet factors and JPSS pair factors

The sources state their theorems with the Godement–Jacquet factors: Jacquet's polynomial
`P` is defined by `L(s, π) = P(q^(-s))⁻¹` (printed page 517), and JPSS 1981 use
`ε(s, π, ψ) = c q^(-ms)` (1.1). The statement proved here, like the published general
statements, uses instead the JPSS 1983 factors of the pair `π × 1` against the trivial
character of `GL_1`: the polynomial `P` of `IsEssentialVector` satisfies
`IsCharacterLPolynomial … 1 π P`, and the epsilon factor is
`IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, m)`, with `ν` self-dual for `ψ`.

### The comparison of the two kinds of factors

For the trivial character the two kinds of factors agree, in every rank. JPSS 1983 write
`L(s, σ)` and `ε(s, σ, ψ)` for the factors of `σ × 1` ((5.1), printed page 420) and compare
them with the Godement–Jacquet factors in (5.2) and (5.4): in (5.2) (printed pages 420–421)
the ideal `I₁` spanned by the integrals against the trivial character of `GL_1` equals the
ideal `I₂` spanned by the Godement–Jacquet integrals of matrix coefficients (through the
ideal `I₃` of the Godement–Jacquet integrals of Whittaker functions), and in (5.4)
(printed page 422) the Whittaker functional equation and the matrix functional equation
of an irreducible `σ` have the same gamma factor. Bushnell, Henniart and Kutzko,
Ann. Sci. ENS 31 (1998), section 1.3, printed page 538, state the character-twist form
`L(χ × π) = L(χπ)`, `ε(χ × π, ψ) = ε(χπ, ψ)` for a quasicharacter `χ`; `χ = 1` is the case
here.

The Library proves this comparison over p-adic fields, in every rank. For irreducible `π`
and a nonzero Whittaker functional `ℓ`, `Whittaker.modelEquiv` (`Whittaker.glModelEquiv`)
identifies `π` with the right-translation representation on the coefficient model of `ℓ`,
so this model has the matrix coefficients of `π`.

- **L-factors.** `GodementJacquet.Padic.isMatrixNormalizedGenerator_model_of_character`
  proves that a polynomial `P` with `IsCharacterLPolynomial … 1 π P` is the normalized
  generator of the Godement–Jacquet matrix integrals on the coefficient model of every
  nonzero `ℓ` (`IsMatrixNormalizedGenerator`). It transports `P` along the ideal
  comparisons `I₁ = I₃` (`RankinSelberg.rankOneMatrixWhittakerComparison`) and `I₂ = I₃`
  (`GodementJacquet.whittakerModelComparison`).
  `GodementJacquet.Padic.exists_modelMatrixNormalizedGenerator` gives one polynomial with
  both certificates: the full pair certificate against `rankOneCharacter 1` and the matrix
  generator property on every such model. So `L(s, π × 1) = L(s, π)`.
- **Gamma factors.** `RankinSelberg.rankOneMatrixFunctionalEquationComparison` proves: if
  the coefficient model of a nonzero `ℓ` has normalized Godement–Jacquet matrix data
  `(P, PDual, c, a)` for `ψ` and a self-dual `ν`
  (`GodementJacquet.Padic.NormalizedMatrixFunctionalEquationData`), then
  `rationalGammaExpression δ c a P PDual`, that is
  `c q^(-as) P(q^(-s)) / PDual(q^(-(1-s)))` with `δ = q⁻¹`, is the JPSS gamma factor of
  `π × 1` for the same `ψ` and `ν`. For irreducible `π` the model is irreducible and of
  Whittaker type, and `GodementJacquet.genericMatrixFunctionalEquation` supplies such
  data for it.
- **Epsilon factors.** In this data `P` and `PDual` are the normalized generators of the
  Godement–Jacquet integrals of the matrix coefficients `f` of the model and of the
  functions `f^ι : g ↦ f(ᵗg⁻¹)`, so `L(s, π) = P(q^(-s))⁻¹`, and `c q^(-as)` is
  `ε(s, π, ψ)`. The JPSS gamma factor of `π × 1` is also the expression
  `rationalGammaExpression δ c' m' P' PDual'` built from the pair epsilon data `(c', m')`
  and the normalized JPSS polynomials `P'` of `π × 1` and `PDual'` of the dual pair
  (`RankinSelberg.genericSymmetricGammaFactor_eq_expression`).
  Both expressions have the same original polynomial, `P' = P`, by the L-factor
  comparison, and both dual polynomials have constant term `1`. So
  `RankinSelberg.rationalGammaExpression_cancel` turns the equality of the two gamma
  expressions into `(c', m') = (c, a)`, that is `ε(s, π × 1, ψ) = ε(s, π, ψ)`; the same
  equality, with the common `P` and `c X^a` cancelled, then identifies the dual polynomials,
  `PDual' = PDual`. The proof of `RankinSelberg.UniformRankOneTwist.uniformRankOneTwist`
  uses this argument in the case where the polynomials are `1`.

Read through this comparison, the Lean theorem is Jacquet's Theorem 1 and JPSS (5.1) with
the Godement–Jacquet factors of the sources. This module states and proves the theorem
with the pair factors only; it does not restate it with the Godement–Jacquet factors.

### Where the comparison enters the proof

This module and [`EssentialConductorFieldReduction`](EssentialConductorFieldReduction.md)
apply no comparison themselves. The assembly passes JPSS pair-factor certificates to the
reductions: the polynomial supplied by `padicSphericalLFactorGeneration`, which is the
JPSS polynomial of `L(s, π × 1)` with Jacquet's Lemma 4 derived from JPSS 1983, (8.4) and
(9.4) (see
[`SphericalLFactorGenerationStatement`](SphericalLFactorGenerationStatement.md)), and the
epsilon factor of `trivialCharacterEpsilon`, the pair epsilon factor of JPSS 1983,
Theorem (2.7), for `π` against the trivial character. The conclusions are stated with the
same pair factors.

The imported proofs do use the comparison. `essentialDualComparison` and
`conductorMinimalityStatement` are proved from the functional equation of the corank-one
integrals against spherical Whittaker functions (JPSS 1981, (4.2), display (3)), stated
with the pair factors of `π × 1` and of the inverse-transpose pullback `× 1`
([`SphericalCorankOneFunctionalEquationStatement`](SphericalCorankOneFunctionalEquationStatement.md)).
Its proof `sphericalCorankOneFunctionalEquation` takes its principal-series gamma input
from `RankinSelberg.localFieldPrincipalSeriesGammaMultiplicativity` (JPSS 1983,
Theorem (3.1)(i), for unramified principal series), which applies the all-field gamma
multiplicativity theorem `AllField.RankinSelberg.gammaMultiplicativity`. Its two-block
proof uses the matrix-to-JPSS gamma comparison for the rank-one test:
`AllField.RankinSelberg.twoBlockGammaRankOne` applies
`twoBlockGammaRankOne_of_generic_matrix` to the all-field
`AllField.GodementJacquet.genericMatrixFunctionalEquation`, and that argument transports
the matrix gamma expressions of the two blocks and of the induced representation through
`gamma_of_submodel_ambient_matrix`, which applies
`rankOneAmbientMatrixFunctionalEquationComparison`.

### Rank one

In rank one the conductor clause is proved through Tate's theory, and the rank-one case
of `PadicConductorExponentStatement` uses it. There `π` is equivalent to the
representation `rankOneCharacter χ` of a continuous character `χ` of `GL_1(K) = K^×` (the
published `tateCharacterModel`), and the pair factors are carried along this equivalence.
`Langlands.GodementJacquet.localTateConductor` proves Tate's local theory for a continuous
character: the Tate zeta integrals of `χ` and of `χ⁻¹` have normalized L-polynomial
generators `P` and `P^∨`, and the functional equation normalized with them has epsilon
factor `c q^(-ms)`, with `m` the least level at which `χ` is trivial. The rank-one JPSS
integrals of `rankOneCharacter χ × 1` and of the dual pair have the same rational values
as the Tate integrals of `χ` and of `χ⁻¹`
(`Langlands.GodementJacquet.tateEqualRankRationalValues_eq_scalar` and
`tateDualEqualRankRationalValues_eq_scalar`), so `P` and `P^∨` are also the normalized
JPSS generators of the original and of the dual pair.
`Langlands.GodementJacquet.tateIsPairEpsilonFactor_of_scalar` uses them as these
generators and transports Tate's functional equation to the JPSS equal-rank equation,
with the same coefficient `c` and exponent `m`. This gives
`IsPairEpsilonFactor q ψ abv ν π (rankOneCharacter 1) (c, m)`.
`Langlands.Conductor.conductorExponent_rankOne_of_localTate` combines it with the level
computations for the character into the rank-one case of the conductor theorem, and
`conductorExponentAt_of_existenceAt` uses that result for `n = 0`. So in rank one the
conductor clause is JPSS (1.1) as written. The two essential-vector propositions,
`PadicEssentialVectorStatement` and `PadicEssentialVectorLevelStatement`, concern rank at
least two only.

## Sources

- H. Jacquet, *A correction to Conducteur des représentations du groupe linéaire*,
  Pacific J. Math. 260 (2012), 515–525, literature ID
  `jacquet-2012-conductor-correction` (printed page 513 + k is PDF page k).
- H. Jacquet, I. I. Piatetski-Shapiro and J. Shalika, *Conducteur des représentations du
  groupe linéaire*, Math. Ann. 256 (1981), 199–214, literature ID `jpss-1981-conductor`
  (PDF page = printed page − 198).
- H. Jacquet, I. I. Piatetski-Shapiro and J. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464, literature ID `jpss-1983-rankin-selberg`, for the
  pair factors and, in (5.1)–(5.4) (printed pages 420–423), their comparison with the
  Godement–Jacquet factors for the trivial character (PDF page = printed page − 365).
- C. J. Bushnell, G. Henniart and P. C. Kutzko, *Correspondance de Langlands locale pour
  GL_n et conducteurs de paires*, Ann. Sci. ENS (4) 31 (1998), 537–560, literature ID
  `bhk-1998-conducteurs-paires`, section 1.3 (printed page 538).

## Lean checks

The module compiles with no errors or warnings. `padicEssentialConductor` was inspected:
universe parameters `uF uV`, axioms `propext`, `Classical.choice` and `Quot.sound`. There
is no `sorry` and no new axiom.
