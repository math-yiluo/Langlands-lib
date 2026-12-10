# Pseudo-coefficients on the Harris similitude group from the real reductive theory

The module `Langlands.Representation.RealReductive.Bridge.HarrisSimilitudePseudoCoefficient`
derives the Harris forms of the Clozel–Delorme pseudo-coefficients from two
statements about general real reductive groups:

- `Langlands.RealReductive.PseudoCoefficientStatement R`, for
  `R = harrisSimilitude D C`: the existence of a bi-`K`-finite pseudo-coefficient
  of a discrete series, for tests with a fixed character of the split component
  `A_G` and traces over the zero group `⁰G`. Clozel–Delorme 1990, §5.2,
  Proposition 4 and its Corollaire, printed pp. 212–213, prove the trace isolation
  for groups with compact centre; the Library statement is the extension of that
  result to a fixed split character, whose conventions are explained on the page
  of `PseudoCoefficientStatement`.
- `Langlands.RealReductive.TemperedEmbeddingStatement`, the presentation of an
  irreducible representation tempered on `⁰G` as a normalized induction from fine
  basic data. Clozel–Delorme 1990, §2.1, printed pp. 198–199, present a globally
  unitary irreducible tempered representation as a normalized induction from
  cuspidal data with an imaginary exponent; the second part of the Library
  statement, used here, is the slice-tempered form obtained by a split twist, as
  explained on the page of `TemperedEmbeddingStatement`.

The module proves both implications below. It does not prove either premise.

## Statements

`HarrisPseudoCoefficientFromRealReductiveStatement D C` is the implication
\[
\texttt{PseudoCoefficientStatement}\ (\texttt{harrisSimilitude}\ D\ C)
\to \texttt{TemperedEmbeddingStatement}
\to \texttt{HarrisDiscreteSeriesPseudoCoefficientStatement}\ D\ C .
\]
`HarrisTraceIsolationFromRealReductiveStatement D C` is the same implication with
conclusion `HarrisDiscreteSeriesTraceIsolationStatement D C` of
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction`.

The four universe levels `u v w h` are those of the two Harris statements: `E`,
`F`, `A` live in `u`, `v`, `w`, and the Hilbert spaces of `RealRepresentation`s
in `h`. The real points `G` of `D.rationalInvolution` and the ambient algebra
`SimilitudeAmbient A` of `harrisSimilitude D C` live in `w`. The premises are
therefore used at `PseudoCoefficientStatement.{w, w, h, h}` (both representation
universes `h`) and `TemperedEmbeddingStatement.{w, w, h}`. Both definitions supply
`Module.Finite ℚ A` by `D.finite_rat`, as `harrisSimilitude` does.

The conclusion `HarrisDiscreteSeriesPseudoCoefficientStatement` asks, for a
character `χ` of the centre of `G`, a Haar measure `μ` on `normOne σ` and an
essentially discrete-series `P₀` with central character `χ⁻¹`, for a left
`K_∞`-finite Harris test function covariant by `χ` with trace `1` on `P₀` and `0`
on every inequivalent tempered representation with central character `χ⁻¹`.

## Comparisons

- `HilbertRepresentation.IsEquivalent.hasTraceOn` (namespace
  `Langlands.RealReductive`): if `π` and `π'` are equivalent by a bounded linear
  isomorphism `e`, a trace of `f` integrated over a subgroup on `π'` is also a
  trace of `f` on `π`. The integrated operator of `π` is `e⁻¹ ∘ T ∘ e`; it is
  trace class with the same trace by the rectangular trace cyclicity
  `operatorTraceCyclicity`, and the vectorwise integrals correspond under `e⁻¹`.
  The two spaces may lie in different universes.
- `harrisSplitCharacter D C χ` restricts `χ` to the split component `A` of
  `harrisSimilitude D C` along `harrisSimilitude_splitComponent_le_center`, and
  `harrisPositiveScalarCharacter D χ` restricts it to the positive real scalars
  along `scalarCentral`.
- `kottwitzTestFunctionOfReal D C f hf` turns a function `f` in
  `TestFunction (harrisSimilitude D C) (χ|_A)` into a Harris test function
  `KottwitzReal.TestFunction σ χ` with the same values. Smoothness is the function
  clause `harrisSimilitudeFunctionBridge`. Compact support on `normOne σ` follows
  from compact support on the zero group through the homeomorphism
  `normOneZeroGroupEquiv`. Covariance under a positive real scalar is covariance
  under the corresponding element of `A` (`mem_harrisSimilitude_splitComponent`).
  The converse construction is `harrisSimilitudeTestFunction`. This follows the
  normalization of Kottwitz 1992: §1, printed pp. 654–655, defines the similitude
  group of a division algebra with involution of the second kind, its multiplier
  and the centralizer `K_∞`, and §3, printed p. 658, takes the archimedean test
  function compactly supported modulo `A_G(ℝ)°` and covariant under it.
- `isLeftCompactFinite_of_isBiFinite`: a function on `G` that transforms by a
  character `ω` of `A` and is bi-`K`-finite for `K = (harrisSimilitude D C).maximalCompact`
  is left `K_∞`-finite. By the group clause `harrisSimilitudeGroupBridge`, each
  `k⁻¹` with `k ∈ K_∞` is `a c` with `a ∈ A` and `c ∈ K_∞ ∩ K`. The translate
  `x ↦ f(k⁻¹ x)` is then `ω(a)` times `x ↦ f(c x)`, an element of the span of the
  two-sided `K`-translates, which is finite-dimensional.
- `action_scalarPoint_of_hasCentralCharacter` and
  `action_splitComponent_of_hasCentralCharacter`: on a representation with central
  character `χ⁻¹`, the positive real scalars act by
  `harrisPositiveScalarCharacter D χ⁻¹` and `A` acts by `(χ|_A)⁻¹`.

## Proof

`harrisPseudoCoefficientFromRealReductive` proves the first statement. Write
`R = harrisSimilitude D C`, and `μ'` for the image of the Haar measure `μ` on the
slice `normOne σ` (`|ν| = 1`, including the component of multiplier `-1` when it
exists) under `normOneZeroGroupEquiv` (a Haar measure on the zero group by
`isHaarMeasure_map_normOneZeroGroupEquiv`), and `δ₀` for the Hilbert
representation `harrisHilbertRepresentation D C P₀`. Then `δ₀` is irreducible,
is a discrete series of `R` for `μ'` by
`isDiscreteSeries_map_normOneZeroGroupEquiv_iff`, and `A` acts on it by
`(χ|_A)⁻¹`. By `harrisSimilitudeConnectedRealPoints`, `R` satisfies
`IsConnectedRealPoints`, the condition that the group comprises the full real
points of an algebraically connected group; the real points themselves need not
be topologically connected. `PseudoCoefficientStatement R` gives a
bi-`K`-finite `f₀` in `TestFunction R (χ|_A)` with trace `1` on `δ₀` over the zero
group, and trace `0` on every normalized induction from basic data, with split
character `(χ|_A)⁻¹`, that is not equivalent to `δ₀`.

The test function is `kottwitzTestFunctionOfReal D C f₀`, left `K_∞`-finite by
`isLeftCompactFinite_of_isBiFinite`. Let `P` be tempered with central character
`χ⁻¹`.

- If `P` is equivalent to `P₀`, then `hasTraceOn_map_normOneZeroGroupEquiv_iff`
  turns the trace `1` of `f₀` on `δ₀` into the Harris trace `P₀.HasTrace μ f₀ 1`, and
  `RealRepresentation.IsEquivalent.hasTrace_iff` moves it to `P`.
- Otherwise, `π = harrisHilbertRepresentation D C P` is irreducible, tempered for
  `R` and `μ'` by `isTempered_map_normOneZeroGroupEquiv_iff`, and has split
  character `(χ|_A)⁻¹`. The second part of `TemperedEmbeddingStatement` gives a
  parabolic pair `Q` and fine basic data `(δ, ν)` with `π` equivalent to
  `Q.normalizedInduction δ ν`. Fine basic data are basic data. The split component
  acts on the induced representation by `(χ|_A)⁻¹`, transported along the
  equivalence. The induced representation is not equivalent to `δ₀`, since
  composing the equivalences would make `P` equivalent to `P₀`. So `f₀` has trace
  `0` on it. `HilbertRepresentation.IsEquivalent.hasTraceOn` gives trace `0` on
  `π`, and `hasTraceOn_map_normOneZeroGroupEquiv_iff` gives `P.HasTrace μ f₀ 0`.

`harrisTraceIsolationFromRealReductive` proves the second statement by composing
with `harrisTraceIsolationFromPseudoCoefficient` of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientTraceIsolation`, which scales the
pseudo-coefficient by the prescribed trace on `P₀`.

The first part of `TemperedEmbeddingStatement` and the conditions on the real part
of the exponent are not used. Of the representation-theoretic comparisons between
`RealRepresentation D C` and `harrisSimilitude D C`, the proof uses only the
temperedness and discrete-series comparisons and the trace comparison over the
norm-one slice. The equivalence of Hilbert representations is the equivalence of
`RealRepresentation`s, since `harrisHilbertRepresentation` keeps the space and the
action.
