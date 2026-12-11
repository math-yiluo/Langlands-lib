# Proof of the reduction for basic representations with imaginary exponent

Module `Langlands.Representation.RealReductive.BasicImaginaryTemperedReductionProof`.

## Statement

`basicImaginaryTemperedReduction : BasicImaginaryTemperedReductionStatement`. Three statements
together imply `BasicImaginaryTemperedStatement R` for every linear real reductive group `R` and
every choice of Borel measurable structures on `⊤ ≤ G` and on `⁰G`:

- `InductionBasicStatement`: unitarity of unitary induction, and admissibility of
  normalized induction with a uniform bound on `K`-type multiplicities;
- `TemperedInductionDecompositionStatement`: unitary induction from irreducible tempered
  data is a finite orthogonal sum of irreducible tempered representations with a common
  central character;
- `NondegenerateLimitTemperedStatement`: unitary nondegenerate limits of discrete series are
  tempered.

The module also proves two lemmas on the existence of traces.

- `exists_hasTraceOn_top`: let `R` be of inner type and `π` an admissible Hilbert
  representation (`Langlands.Archimedean.IsAdmissible` for `K`) with `K`-type multiplicities
  bounded by `C` (`HasKTypeMultiplicityBound`). Then for every Borel measurable structure on
  `⊤ ≤ G`, every Haar measure `μ` on `⊤` and every smooth compactly supported `f`, `π` has a
  trace on `(⊤, μ, f)`.
- `exists_hasTraceOn_zeroGroup`: under the same hypotheses, for every Haar measure `μ` on `⁰G`
  and every test function `f` for a character `χ` of the split component, `π` has a trace on
  `(⁰G, μ, f)`.

Both follow from the global character theorem `globalCharacter` (module
`Langlands.Representation.RealReductive.GlobalCharacterProof`).

- On `⊤`, the given measurable structure is the subspace structure of the Borel structure of
  `G`, since both are Borel (`Subtype.borelSpace`). The image of `μ` in `G` is a Haar measure,
  because `⊤ ≃* G` is a topological isomorphism (`MulEquiv.isHaarMeasure_map`). The global
  trace that `globalCharacter` gives for this measure is a trace on `⊤` for the pullback
  measure, which is `μ` again (`MeasurableEmbedding.comap_map`).
- On `⁰G`, `globalCharacter` makes the integrated operator of every test function trace class,
  and `hasTraceOn_iff_integratedOperator` turns this into a trace.

## Proof of the reduction

Let `R` have connected real points, let `P` be a parabolic pair and `(δ, ν)` basic data for
`P` (`ParabolicPair.IsBasicData`: `P` is cuspidal and `δ` is an irreducible discrete series or
a unitary nondegenerate limit of discrete series of `M`). Assume that `Re ν` vanishes on the
trace-orthogonal complement of `𝔞_G`, and let `π = π_{δ,ν}`. The route follows Clozel–Delorme,
*Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs. II* (1990): basic
representations and their unitarity for imaginary exponents, printed p. 194; the induced
model, §1.3, printed p. 198; the finite decomposition of a basic representation with
imaginary exponent, §2.1, equation (2.1), printed p. 199, with the analogue for limits of
discrete series in §2.2, Remark 3, printed p. 201.

1. *Inner type.* A group with connected real points is of inner type
   (`connectedRealPointsInnerType`, module
   `Langlands.Representation.RealReductive.InnerTypeConnectedProof`).
2. *The positive character.* Apply `ParabolicPair.exists_positiveCharacter` to `l = Re ν`. This
   gives a continuous positive character `c` with `c(exp H) = e^{Re ν(H)}` on `𝔞`. It is `1` on
   `⁰G` (`RealReductiveGroup.character_eq_one_of_mem_zeroGroup`).
3. *The unitary representation.* Let `η = i Im ν`. Then `ν - η = Re ν`, so
   `c(exp X) = e^{(ν - η)(X)}`. The basic-data condition does not involve the exponent, so
   `(δ, η)` is basic. `δ` is unitary and irreducible (`IsBasicData.isUnitary`,
   `IsBasicData.isIrreducible`), and `η` has zero real part, so `π₀ = π_{δ,η}` is unitary by
   `InductionBasicStatement`.
4. *The twist.* `ParabolicPair.exists_normalizedInduction_twist_equiv` gives an isometric
   isomorphism `e : π → π₀` with `e (π(g) x) = c(g) π₀(g) (e x)`. This is the first conjunct of
   the target. Since `c = 1` on `⁰G`, `π` is unitary on `⁰G`.
5. *Temperedness of `δ`.* If `δ` is a discrete series, it is tempered
   (`isTempered_of_isDiscreteSeries`). If it is a unitary nondegenerate limit of discrete
   series, it is tempered for a Haar measure of `⁰M` by `NondegenerateLimitTemperedStatement`.
6. *Decomposition of `π₀`.* `TemperedInductionDecompositionStatement`, applied to `δ`, `η` and a
   Haar measure of `⁰G`, gives intertwining isometries `ι i : τ_i → π₀`, `i < n`, with pairwise
   orthogonal ranges spanning `π₀`. Each `τ_i` is irreducible and tempered, and the centre acts
   on `π₀` and on each `τ_i` by a common character `ω`.
7. *Decomposition of `π`.* Let `σ_i = c ⊗ τ_i` (`HilbertRepresentation.twist`) and
   `e_i = e⁻¹ ∘ ι i`. Then:
   - each `e_i` intertwines `σ_i` with `π` (`twist_intertwining_of_equiv`);
   - the ranges stay pairwise orthogonal and still span `π` (`orthogonal_comp_equiv`,
     `iSup_range_comp_equiv`);
   - each `σ_i` is irreducible (`isIrreducible_twist`) and tempered (`isTempered_twist`, since
     `c = 1` on `⁰G`);
   - the centre acts on `π` and on each `σ_i` by `c|_{Z(G)} · ω`
     (`hasCentralCharacter_of_equiv`, `hasCentralCharacter_twist`).
8. *Traces.* `InductionBasicStatement` gives a constant `C` such that `π_{δ,ν}` is admissible
   with `K`-type multiplicities bounded by `C`. By `exists_hasTraceOn_top` and
   `exists_hasTraceOn_zeroGroup`, `π` has traces on `(⊤, μ, f)` for smooth compactly supported
   `f` and on `(⁰G, μ, f)` for test functions. By `hasTraceOn_orthogonalSum` (module
   `Langlands.Representation.RealReductive.OrthogonalSumTrace`), each such trace is the sum of
   traces of the `σ_i`.
