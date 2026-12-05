# Clozel–Delorme pseudo-coefficients from trace isolation and nonvanishing

The module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction` states two
propositions about the traces of left `K_∞`-finite test functions on the Harris similitude
group and proves that together they imply
`Langlands.Shimura.KottwitzReal.HarrisDiscreteSeriesPseudoCoefficientStatement`
(module `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`), the Clozel–Delorme
pseudo-coefficients on the tempered spectrum. The file states the two propositions and does
not prove them.

Notation: `G` is the group of real points of `D.rationalInvolution`, `G₁ = normOne` the
section `|ν| = 1`, `K_∞ = D.archimedeanCentralizer C`, `χ` a character of the centre of
`G`, and `μ` a Haar measure on `G₁`. A test function is a `TestFunction σ χ`, it is left
`K_∞`-finite when `IsLeftCompactFinite D C f.toFun` holds, and "trace `c`" means
`P.HasTrace μ f.toFun c`: the integrated operator over `G₁` is trace class with trace `c`.

## Statements

### Trace isolation

`HarrisDiscreteSeriesTraceIsolationStatement D C`: for every `χ`, every Haar measure `μ`
on `G₁`, every `P₀ : RealRepresentation D C` with `P₀.IsDiscreteSeries μ` and central
character `χ⁻¹`, every left `K_∞`-finite test function `f` and every `c : ℂ` such that
`f` has trace `c` on `P₀`, there is a left `K_∞`-finite test function `g` that has trace
`c` on `P₀` and trace `0` on every `P : RealRepresentation D C` with central character
`χ⁻¹`, `P.IsTempered μ` and `¬ P.IsEquivalent P₀`.

Origin. This is the Paley–Wiener content of Clozel–Delorme 1985, Proposition 1.1 (printed
p. 385): for a discrete-series representation `δ₀` of a real reductive group `G` (under the
hypotheses of that note) and every `r > 0` there is a smooth function
`f₀ ∈ C_c^∞(G, K)_r`, finite under left and right translations by `K` and supported in the
ball of radius `r`, with `trace δ₀(f₀) = 1` (condition (i)) and `trace π(f₀) = 0` for every
basic representation `π` of `G` other than `δ₀` (condition (ii)). Section 2 of that note
(printed p. 385) begins with a function `f₁` given by the invariant Paley–Wiener theorem of
the authors' earlier work, normalized by `trace δ₀(f₁) = 1` and vanishing only on the basic
representations other than `δ₀` induced from discrete-series data of a Levi subgroup
(condition (ii)′); the vanishing on all other basic representations is the assertion of
Proposition 1.1. Clozel–Delorme 1990, §5.2, proves the full statement as the Corollaire
(existence of pseudo-coefficients, printed p. 213) of its Proposition 4 (printed p. 212: for
`G` with compact centre, every discrete admissible linear form on the Grothendieck group is
`π ↦ trace π(f)` for some `K`-finite `f`): the linear form equal to `1` on `δ₀` and `0` on
the other basic representations is compatible with the relations of the Paley–Wiener
theorem because a discrete-series representation does not occur in them
(Langlands' disjointness theorem). Given `f₀`, the
function `g = c · f₀` has the traces required above. The proposition is phrased with an
arbitrary trace `c` taken from a given `f` so that it says nothing about the value of a
character at a particular test function: if every left `K_∞`-finite test function had
trace `0` on `P₀`, the proposition would hold with `g = 0`. The pseudo-coefficient
statement implies it (multiply a pseudo-coefficient by `c`; `P₀` is tempered by
`RealRepresentation.isTempered_of_isDiscreteSeries`, module
`Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace`), and together with the nonvanishing
statement below it implies the pseudo-coefficient statement.

The statement differs from the setting of the sources as the target does; the *Scope*
paragraph of `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs.md` lists the
differences: traces are integrals over `G₁`, which may meet the component of negative
multiplier; the test functions are `TestFunction`s, covariant by `χ` under the positive
real scalars; only left `K_∞`-finiteness is asked; and the vanishing is asserted on
tempered representations, which the sources reach through the classification of tempered
representations by basic representations (Clozel–Delorme 1990, §2.1, printed p. 198).

### Nonvanishing of characters

`HarrisCharacterNonvanishingStatement D C`: for every `χ`, every Haar measure `μ` on `G₁`
and every `P : RealRepresentation D C` with central character `χ⁻¹` there are a left
`K_∞`-finite test function `f` and a number `c ≠ 0` such that `f` has trace `c` on `P`.

Origin. Clozel–Delorme's Proposition 1.1(i) normalizes the pseudo-coefficient by
`trace δ₀(f) = 1`; that some `K`-finite test function has nonzero trace on `δ₀` is part of
it. The statement here asks this for every `P`, with the following argument, which uses no
Paley–Wiener theory.

The group `K_∞` contains the nonzero real scalars (`realScalar_mem_archimedeanCentralizer`,
module `Langlands.Shimura.Unitary.SimilitudeGroupSchemeAutomorphic`) and is not compact.
Its intersection `K₁ = K_∞ ∩ G₁` is compact: the elements of `K_∞` with multiplier one form
the subgroup `D.archimedeanCompact C`, which `archimedeanCompact_eq_comap`
(module `Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact`) identifies with
the compact group `harrisCompactPart` (`isCompact_harrisCompactPart`), and the multipliers
of `K₁` lie in `{1, -1}`. Every element of `K_∞` is a positive real scalar times an element
of `K₁`. The positive scalars act on `P` through `χ⁻¹`, and by the covariance of test
functions a left translate of a test function by a positive scalar is a multiple of it, so
the `K_∞`-isotypic decomposition of `P` and the left `K_∞`-finiteness of a test function
are those for `K₁`.

Since the space of `P` is nonzero and `P` is admissible, some irreducible representation `τ`
of `K₁` occurs in `P` with a finite-dimensional isotypic component, whose projection is
`E_τ = ∫_{K₁} dim τ · conj(ξ_τ(k)) P(k) dk` for the normalized Haar measure of `K₁` (`ξ_τ`
the character of `τ`). Let `φₙ` be smooth functions with compact support in `G₁`,
concentrating at `1` with integral `1` against `μ`, extended to test functions by
`TestFunction.ofNormOne` (module `Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension`);
the continuity of the split character required there follows from the continuity of the
scalar action of `P` on a nonzero vector. The left convolutions
`fₙ(g) = ∫_{K₁} dim τ · conj(ξ_τ(k)) φₙ(k⁻¹g) dk` are left `K_∞`-finite test functions, and
the left invariance of `μ` gives `P(fₙ) = E_τ P(φₙ)`. Then
`trace (E_τ P(φₙ)) = trace (E_τ P(φₙ) E_τ)` tends to `trace E_τ`, the positive dimension of
the `τ`-isotypic component, so some `fₙ` has nonzero trace. The integrated operators of left
`K_∞`-finite test functions are trace class by
`isTraceClass_integratedTestFunction_of_isFiniteVector`
(module `Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace`).

### The reduction

`HarrisDiscreteSeriesPseudoCoefficientReductionStatement D C` is the implication

`HarrisDiscreteSeriesTraceIsolationStatement D C →
  HarrisCharacterNonvanishingStatement D C →
  HarrisDiscreteSeriesPseudoCoefficientStatement D C`,

all with the universe parameters `u v w h`, and
`harrisDiscreteSeriesPseudoCoefficientReduction` proves it.

## Proof

`isLeftCompactFinite_linearCombination_unit` shows that the one-term linear combination
`TestFunction.linearCombination (fun _ : Unit => a) (fun _ => g)` (module
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction`) is left `K_∞`-finite when `g`
is: its function is `a • g.toFun`, and `IsFiniteVector.smul`
(module `Langlands.Representation.FiniteVectors`) applies.

For `harrisDiscreteSeriesPseudoCoefficientReduction`, fix `χ`, `μ` and the essentially
discrete-series representation `P₀` with central character `χ⁻¹`.

1. The nonvanishing statement applied to `P₀` gives a left `K_∞`-finite `f` with trace
   `c ≠ 0` on `P₀`.
2. The isolation statement applied to `f` and `c` gives a left `K_∞`-finite `g` with trace
   `c` on `P₀` and trace `0` on every tempered `P` with central character `χ⁻¹` that is
   not equivalent to `P₀`.
3. The pseudo-coefficient is `c⁻¹ · g`, written as
   `TestFunction.linearCombination (fun _ : Unit => c⁻¹) (fun _ => g)`; it is left
   `K_∞`-finite by the lemma above.
4. Let `P` be tempered with central character `χ⁻¹`. If `P` is equivalent to `P₀`, then
   `g` has trace `c` on `P` by `RealRepresentation.IsEquivalent.hasTrace_iff`
   (module `Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence`), and
   `RealRepresentation.hasTrace_linearCombination` gives the trace `c⁻¹ · c = 1` of
   `c⁻¹ · g`. Otherwise `g` has trace `0` on `P` by step 2, and the same lemma gives the
   trace `c⁻¹ · 0 = 0`.

## Sources

- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes réductifs
  réels*, C. R. Acad. Sci. Paris Sér. I 300 (1985), 385–387: Proposition 1.1 and §2
  (printed p. 385); the closing remark on a noncompact centre (printed p. 387).
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
  réductifs. II*, Ann. Sci. ÉNS (4) 23 (1990), 193–228: §2.1 (printed p. 198); §5.2,
  Proposition 4 (printed p. 212) and its Corollaire (printed p. 213).
