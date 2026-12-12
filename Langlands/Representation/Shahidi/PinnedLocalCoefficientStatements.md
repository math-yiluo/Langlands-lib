# Pinned local coefficients of pairs of generic representations

> **Superseded for general ranks.** Stabilization over all sufficiently large compact open
> additive subgroups fails in ranks `(2, 1)`. See the [counterexample and the Levi condition](LeviJacquetIntegral.md).
> In ranks `(1, 1)` the two stabilization conditions agree.
> Use the [Levi-stabilized statements](LeviPinnedLocalCoefficientStatements.md) for the following results.
>
> | Earlier statement | Replacement |
> | --- | --- |
> | `UniformLocalCoefficientGammaStatement` | `LeviUniformLocalCoefficientGammaStatement` |
> | `PinnedLocalCoefficientGammaStatement` | `LeviPinnedLocalCoefficientGammaStatement` |
> | `PinnedLocalCoefficientEvaluationStatement` | `LeviPinnedLocalCoefficientEvaluationStatement` |
> | `PinnedLocalCoefficientReductionStatement` | `LeviPinnedLocalCoefficientReductionStatement` |
>
> The reduction is an implication. Its validity alone cannot supply its hypotheses.

Module `Langlands.Representation.Shahidi.PinnedLocalCoefficientStatements`, namespace
`Langlands.Shahidi`. The module states four propositions and proves one implication,
`localCoefficientGamma_of_uniform`. It proves none of the four propositions.

## Setting

`F` is a p-adic field with its canonical topology, `ψ` a nontrivial unitary additive
character of `F`, and `ν` the Haar measure on `F` self-dual for `ψ`. The Lean ranks
`m + 1` and `n + 1` are the ranks of irreducible admissible generic representations
`π₁` of `GL_(m+1)(F)` and `π₂` of `GL_(n+1)(F)` (`Whittaker.IsGeneric` includes
irreducibility and admissibility), and `ω` is the central character of `π₂`
(`Classification.HasGLCentralCharacter`).

Shahidi's local coefficient `C_χ(s, π₁ ⊗ π₂)` is defined on printed page 68 of Shahidi
1984 by `λ'(A(s, π, w_(m,n)) f) = C_χ(s, π)⁻¹ λ(f)`. Three Haar measures enter: `μ` on the
`(n+1) × (m+1)` matrices for the intertwining integral `A`, `μJ` on the same matrices for
the Jacquet functional `λ` on `I(s, π₁ ⊗ π₂)`, and `μJ'` on the `(m+1) × (n+1)` matrices for
the Jacquet functional `λ'` on `I(-s, π₂ ⊗ π₁)`. The Library predicate
`IsLocalCoefficientGammaComparison F ψ ν π₁ π₂ ω μ μJ μJ'` (module
`LocalCoefficientGammaStatement`) says that the local coefficient exists for these measures
(`IsShahidiLocalCoefficient`) and equals `ω(-1)^(m+1) G`, where `G` is the JPSS gamma factor
`γ(s, π₁ × π̃₂, ψ)` (`IsPadicSymmetricGammaFactor` for `ν` and the smooth contragredient of
`π₂`). Both are rational functions of `q^{-s}`.

`rectangularMeasure μ₀ a b` is the product of copies of a Haar measure `μ₀` on `F` over the
entries of the `a × b` matrices.

## The statements

**`UniformLocalCoefficientGammaStatement`.** For `ψ` of conductor zero and every `ν`
self-dual for `ψ`:

- for all `m n` there are Haar measures `ν_I`, `ν_J` on `F` such that for all generic `π₁`,
  `π₂` and the central character `ω` of `π₂` the comparison holds with the measures
  `rectangularMeasure ν_I (n+1) (m+1)`, `rectangularMeasure ν_J (n+1) (m+1)` and
  `rectangularMeasure ν_J (m+1) (n+1)`;
- for all `n > 0` there is an equal-rank measure datum `d` over the integer ring with
  `IsEqualRankGeometricNormalized ψ F.canonicalTopologicalData.shahidiAbsoluteValue d`
  such that for all generic `π₁`, `π₂` of `GL_(n+1)(F)` the comparison holds with
  `d.intertwining`, `d.jacquet` and `d.swappedJacquet`.

This is `LocalCoefficientGammaStatement` with the measures and the datum chosen before the
representations. Shahidi 1984 says on printed page 68, after announcing Theorem 5.1: "It is
not hard to show that these normalized measures are in fact independent of the
representations π₁ and π₂."

**`localCoefficientGamma_of_uniform`** (proved): `UniformLocalCoefficientGammaStatement`
implies `LocalCoefficientGammaStatement`, at the same universes. The proof moves the
existential quantifiers past the representations.

**`PinnedLocalCoefficientGammaStatement`.** For every nontrivial unitary `ψ`, of any
conductor, every `ν` self-dual for `ψ`, all `m n`, generic `π₁`, `π₂` and the central
character `ω` of `π₂`, the comparison holds with all three measures built from `ν`:
`rectangularMeasure ν (n+1) (m+1)` twice and `rectangularMeasure ν (m+1) (n+1)`. This is
Theorem 5.1 with the normalization fixed to the self-dual one, in the general form: all
generic pairs, every `ψ`. It does not assume `ψ` of conductor zero, which
`LocalCoefficientGammaStatement` assumes.

**`PinnedLocalCoefficientEvaluationStatement`.** For `ψ` of conductor zero, every `ν`
self-dual for `ψ` and all `m n`, there exist generic `π₁` of `GL_(m+1)(F)` and `π₂` of
`GL_(n+1)(F)` in universe `uV`, with central character `ω` of `π₂`, for which the pinned
comparison holds. The source states no such evaluation with self-dual measures; the
statement isolates the single fact per pair of ranks that fixes the scale (see "The pin"
below). The intended witnesses are unramified generic principal series, for which the
Library proves the value of the two-block open-cell sum (`unramifiedOpenCellSum :
UnramifiedOpenCellSumStatement`, module `UnramifiedOpenCellSumProof`) and treats the
spherical block-swap intertwining integral (modules `BlockSwapSpherical…`).

**`PinnedLocalCoefficientReductionStatement`.** `UniformLocalCoefficientGammaStatement`
and `PinnedLocalCoefficientEvaluationStatement` imply
`PinnedLocalCoefficientGammaStatement`, at the same universes.

No statement of this module repeats a statement of the Library. The uniform form is the
stronger form of `LocalCoefficientGammaStatement`, which is derived from it here; the
pinned form is not implied by the uniform form alone.

## The measures of each component

| Component | Lean | Measures |
|---|---|---|
| Whittaker uniqueness on `I(s, π₁ ⊗ π₂)` and `I(-s, π₂ ⊗ π₁)` | `ShahidiInducedWhittakerMultiplicityOneStatement` (`ψ` of conductor zero) | none |
| Rodier heredity, every block parabolic | `Langlands.inducedWhittakerType : InducedWhittakerTypeStatement` (proved) | none |
| Stabilization of both Jacquet integrals | `ShahidiJacquetStabilizationStatement` | `ν_J`, `ν_J'` arbitrary and independent |
| Existence of `C_χ` | `ShahidiLocalCoefficientExistenceStatement` | intertwining `ν`, `ν_J`, `ν_J'` arbitrary |
| Theorem 5.1, existential | `LocalCoefficientGammaStatement` | `ν_I`, `ν_J` (and `d`) chosen after `π₁`, `π₂` |
| Theorem 5.1, uniform | `UniformLocalCoefficientGammaStatement` | `ν_I`, `ν_J` (and `d`) chosen before `π₁`, `π₂` |
| Evaluation | `PinnedLocalCoefficientEvaluationStatement` | the self-dual `ν` for all three |
| Pinned comparison | `PinnedLocalCoefficientGammaStatement` | the self-dual `ν` for all three |

`ShahidiInducedWhittakerMultiplicityOneStatement`, `ShahidiJacquetStabilizationStatement`
and `ShahidiLocalCoefficientExistenceStatement` are in module `JacquetStatements`, namespace
`Langlands.PadicField.TopologicalData`, for fixed topological data and ranks. The theorem
`Langlands.inducedWhittakerType` is in module `InducedWhittakerTypeProof`.

The following remarks are elementary and are not proved in Lean.

**Scaling.** In the defining relation, multiplying `μ` by `a > 0` multiplies `A` by `a`,
hence divides `C` by `a`; multiplying `μJ` by `b` and `μJ'` by `b'` multiplies `C` by
`b / b'`. In the comparison forms (`LocalCoefficientGammaStatement` and the uniform,
evaluation and pinned statements of this module) the two Jacquet measures of one
coefficient are products of one Haar measure `ν_J` on `F`; at equal ranks
`IsEqualRankGeometricNormalized.radical_coordinates` gives `d.jacquet = d.swappedJacquet`.
A common rescaling of `ν_J` gives `b = b'`, since both matrix spaces have `(m+1)(n+1)`
entries, so there `C` does not depend on `ν_J`. The stabilization and existence statements
keep `ν_J` and `ν_J'` independent, and there `C` depends on their ratio.

**Only the intertwining measures enter the composition `A'(-s) A(s)`.** Let
`A(s) : I(s, π₁ ⊗ π₂) → I(-s, π₂ ⊗ π₁)` and let `A'(-s)` be the opposite operator. For the
opposite coefficient `C'(-s)` of `(π₂, π₁)`, use the same two Jacquet functionals with their
measures exchanged: `λ'` on `I(-s, π₂ ⊗ π₁)` is now the source functional and `λ` on
`I(s, π₁ ⊗ π₂)` the target. The two relations converge on opposite half-planes; compared
after meromorphic continuation to a common domain, they give
`λ(A'(-s) A(s) f) = C'(-s)⁻¹ C(s)⁻¹ λ(f)`. The Jacquet scales cancel in `C(s) C'(-s)`, and only
the measures of `A` and `A'` remain.

**Signs: from Shahidi's operators to the signed lifts.** Shahidi's `A(s, π, w)` uses the
unsigned block permutation and its inverse (Shahidi 1984, (0.1); the Library's
`Shahidi.blockWeyl`, module `Shahidi.Geometry`). Let `r₁`, `r₂` be the ranks and `ω₁`, `ω₂`
the central characters of `π₁`, `π₂`. The pinned comparison for `(π₁, π₂)` and for
`(π₂, π₁)` gives `C(s) C'(-s) = ω₂(-1)^(r₁) ω₁(-1)^(r₂) γ(s, π₁ × π̃₂, ψ) γ(-s, π₂ × π̃₁, ψ)`.
So the unsigned composite multiplied by the gamma product is `ω₁(-1)^(r₂) ω₂(-1)^(r₁)`,
which can be `-1`. The gamma composition
`NormalizedIntertwining.SquareIntegrableTwoBlockGammaCompositionStatement` is stated through
`GammaCompositionFor`, whose presentations `IsSelfDualUnnormalizedPresentation` use the
self-dual measure for both intertwining operators, no Jacquet measure, and the Tits lift
`weylRepresentative` of module `NormalizedIntertwining.Basic` as Weyl representative. As the
Markdown of that module explains, the two representatives enter the composite through
`w_{σ⁻¹} w_σ`, a block-diagonal sign matrix in the Levi subgroup, and the covariance of the
induced representation multiplies the composite by
`∏_{(i,j) ∈ inv(σ)} ω_{π_i}(-1)^{N_j} ω_{π_j}(-1)^{N_i}`. For two blocks this is
`ω₁(-1)^(r₂) ω₂(-1)^(r₁)`, the same factor, so with the signed lifts the composite multiplied
by the gamma product is `1`.

## Order of dependence

1. Whittaker uniqueness on the two-block induced representations, from Rodier heredity
   (`Langlands.inducedWhittakerType`, any block shape, the unnormalized induction
   `Induction.smoothInduced`), then stabilization of the Jacquet integrals and existence of
   `C_χ` (Shahidi 1981, Theorem 3.1, printed page 333; Shahidi 1984, page 68).
2. Multiplicativity, on each side separately. Coefficient side: Shahidi 1981,
   Proposition 3.2.1 (printed page 336), factors `C_χ` along the decomposition of the
   intertwining operator of Theorem 2.1.1, with the radical measures chosen compatibly in
   (2.1.3) (printed pages 309–310). Shahidi 1981, Theorem 3.2.1 (printed pages 339–340),
   writes `ε'` for the full swap as the product of the `ε'` of the factors, assuming the
   identifications of each of these `ε'` with the corresponding local coefficient; it is
   the product formula of the coefficients, not an independent multiplicativity of `ε'`.
   Gamma side: JPSS 1983, Theorem (3.1) (printed pages 404–405). Shahidi 1984 uses the
   coefficient product and JPSS (3.1) on printed pages 103–104 to reduce Theorem 5.1 to
   supercuspidal pairs. Multiplicativity needs Whittaker uniqueness for inductions with
   three or more blocks; Rodier heredity above covers every block shape.
3. The supercuspidal case (Shahidi 1984, Lemmas 5.1 and 5.2 and Proposition 5.3, printed
   pages 104–106), giving `UniformLocalCoefficientGammaStatement` with the independence
   remark of page 68, and `LocalCoefficientGammaStatement` by
   `localCoefficientGamma_of_uniform`.
4. `PinnedLocalCoefficientEvaluationStatement`, independently of 2 and 3.
5. `PinnedLocalCoefficientReductionStatement`, then `PinnedLocalCoefficientGammaStatement`.

## The pin, including `m ≠ n`

This is the intended proof of `PinnedLocalCoefficientReductionStatement`; the module does
not carry it out.

1. Fix `F`, `ψ` of conductor zero and `m n`. The uniform statement gives Haar measures
   `ν_I`, `ν_J`, so `ν_I = c ν` for a real `c > 0` that does not depend on `π₁`, `π₂`. By the
   scaling remarks, with the self-dual measures `C_sd = c^((m+1)(n+1)) ω(-1)^(m+1) G` for
   every generic pair of these ranks.
2. The evaluation gives one pair with `C_sd = ω(-1)^(m+1) G`. Here `C_sd ≠ 0`
   (`IsLocalCoefficient` makes its value nonzero on a right half-plane), so
   `c^((m+1)(n+1)) = 1` and `c = 1`. This holds for `m = n` and for `m ≠ n` alike, and gives
   the pinned comparison for `ψ` of conductor zero.
3. A nontrivial `ψ` of any conductor is `x ↦ ψ₀(a x)` with `ψ₀` of conductor zero and
   `a ∈ Fˣ`, and its self-dual measure is `|a|^(1/2)` times that of `ψ₀`. The gamma side
   changes by the change-of-character laws of the pair factors (modules
   `PairFactorCharacterChangeProof` and `EqualRankEpsilonCharacterChangeProof`, together
   with the unchanged L-factors), and the local-coefficient side by conjugating the
   Jacquet integrals with a diagonal element. Both sides change by the same factor.

**A second argument, examined.** Put `κ = C_sd / (ω(-1)^(m+1) G)`. Suppose the factorization
of the coefficient holds for the fixed self-dual product measures, with Jacquet functionals
compatible under the factorization and under induction in stages; this has to be checked,
since Shahidi 1981 chooses the radical measures of the factors compatibly ((2.1.3)) before
Proposition 3.2.1 multiplies the coefficients. Then, with JPSS (3.1) on the gamma side, `κ`
is multiplicative in each variable, and the existential comparison makes `κ` a positive
real. Let `π₁` and `π₂` have ranks `r₁ < r₂`. If `κ = 1` at equal ranks, then the
equal-rank case for the principal series induced from `r₂` copies of one character `χ`,
against `π₂`, gives `κ(χ, π₂)^(r₂) = 1`, so `κ(χ, π₂) = 1`; completing `π₁` by `r₂ - r₁`
characters to rank `r₂` then gives `κ(π₁, π₂) = 1`, and `r₁ > r₂` is symmetric. This needs
`κ = 1` at all equal-rank pairs, which the equal-rank part of
`LocalCoefficientGammaStatement` does not supply: as the Markdown of that module explains
(the argument is not proved in Lean), the geometric predicate
`IsEqualRankGeometricNormalized` leaves the scale of the intertwining measure free at ranks
at least two. In the source the pairing equations of item 1 fix it: Lemma 1.1 (printed
pages 73–74) and Proposition 1.2 (printed page 74), in the equal-rank construction of §1,
whose second block is unitary and supercuspidal. The
argument also takes the positivity of `κ` from the existential comparison; it leads from
that comparison to the pinned one, not back. An evaluation is needed in either route; with
the measures chosen before the representations, one evaluation per pair of ranks suffices
and multiplicativity is not needed for the pin.

## Sources

- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`): definition of
  `C_χ` and the independence of the normalized measures, printed page 68; the
  intertwining operator (0.1); the measures, printed pages 73–77 (Lemma 1.1, printed
  pages 73–74; Proposition 1.2, printed page 74); Theorem 5.1, printed page 103, proof
  printed pages 103–106.
- F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297–355
  (`shahidi-1981-certain-l`): (2.1.3) and Theorem 2.1.1, printed pages 309–310; Theorem
  3.1, printed page 333; Proposition 3.2.1, printed page 336; Theorem 3.2.1, printed pages
  339–340.
- H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464 (`jpss-1983-rankin-selberg`): Theorem (3.1),
  printed pages 404–405; Section 2.3, printed pages 386–387 (Rodier's proposition).
- F. Rodier, *Modèles de Whittaker des représentations admissibles des groupes réductifs
  p-adiques quasi-déployés*, author manuscript (`rodier-whittaker-author-manuscript`):
  heredity of Whittaker uniqueness under parabolic induction, Chapter V.2, Theorem 4.
