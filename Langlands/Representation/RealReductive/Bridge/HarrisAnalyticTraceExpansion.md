# The analytic trace expansion of the Harris similitude group from the general theory

Module `Langlands.Representation.RealReductive.Bridge.HarrisAnalyticTraceExpansion`.

`harrisAnalyticTraceExpansionReduction` proves
`HarrisAnalyticTraceExpansionReductionStatement D C`. This statement says that four Library
propositions imply `HarrisAnalyticTraceExpansionStatement D C` of
`Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement`. Three of them are taken at the
realization `harrisSimilitude D C` of the real similitude group \(G\) as a linear real
reductive group:

- `CharacterExpansionTraceStatement (harrisSimilitude D C)`: the expansion of the trace of an
  irreducible admissible representation in traces of basic representations, with integer
  coefficients;
- `BasicImaginaryTemperedStatement (harrisSimilitude D C)`: the finite orthogonal decomposition
  into tempered irreducible summands of a basic representation whose exponent is imaginary off
  the central split Lie algebra;
- `InducedTraceHolomorphyStatement (harrisSimilitude D C)`: traces of normalized induction are
  entire in the exponent.

The fourth premise is the global proposition `InductionBasicStatement.{w, w, h}`, which has no
group argument. It quantifies over every linear real reductive group of inner type whose
algebra and group live in the universe `w`, with inducing Hilbert spaces in `h`. For each such
group and parabolic pair it asserts that normalized induction from unitary data at an
imaginary exponent is unitary, that induction in stages holds, and that for irreducible unitary
inducing data every induced representation is admissible, with one bound on the `K`-type
multiplicities for all complex exponents. The proof uses only the admissibility clause, specialized to
`harrisSimilitude D C` (see *Imaginary points* below). The premise itself is the full global
proposition.

The universe parameters of the four premises are those of `harrisSimilitude D C`, whose algebra
and group both live in the universe `w` of `A`, and of the Hilbert spaces `h` of the
representations in `HarrisAnalyticTraceExpansionStatement`. The module does not prove the four
premises; it proves the implication.

## The centre

`exists_exp_mul_of_mem_center`: for a group of inner type, every central `z` is
`exp(H) · z₁` with `H` in the central split Lie algebra `R.lieSplitComponent` and `z₁` central
and in the zero group `⁰G`. By `G = ⁰G × A_G` (`zeroSplitEquiv`), `z = m · a` with `m ∈ ⁰G` and
`a = exp H` in the split component. The element `a` is central
(`splitComponent_le_center`), so `m = z a⁻¹` is central and `m a = a m`.

## Representations of the Harris group

- `exists_realRepresentation_of_isIrreducible`: an irreducible Hilbert representation of `G`,
  with space in any universe, that is admissible for the maximal compact subgroup of
  `harrisSimilitude D C` is isometric, equivariantly, to a `RealRepresentation D C` with space
  in the universe `h`. Its space is separable
  (`separableSpace_of_isTopologicallyIrreducible`, `G` being second countable), so the
  representation clause of `harrisSimilitudeBridge` applies.
- `isAdmissible_maximalCompact`: a `RealRepresentation` with central character `χ⁻¹` is
  admissible for that maximal compact subgroup, by the other representation clause of
  `harrisSimilitudeBridge`; the split component acts through `χ⁻¹` restricted to it
  (`harrisSimilitude_splitComponent_le_center`).
- `hasTrace_of_hasTraceOn`: a trace on `⁰G`, for the pushforward of a measure `μ` on the
  norm-one group along `normOneZeroGroupEquiv`, of a Hilbert representation isometric to a
  `RealRepresentation Q` is a trace of `Q` for `μ` (`HasTraceOn.of_linearIsometryEquiv` and
  `hasTraceOn_map_normOneZeroGroupEquiv_iff`).

## One basic representation

`exists_basicTraceFamily`: let `(P, δ, ν)` be basic data of `harrisSimilitude D C` whose
normalized induced representation `π_{δ,ν}` has central character `χ⁻¹`. Then there are
`k`, functions `t f : ℂ^k → ℂ` for the test functions `f` of `TestFunction σ χ`, and
`ν' ∈ ℂ^k` such that

- `t f ν'` is the trace of `f` on `π_{δ,ν}` on `⁰G`, for the pushforward of `μ`;
- every `t f` is entire;
- at every imaginary point `i y`, `y ∈ ℝ^k`, there are finitely many tempered
  `RealRepresentation`s with central character `χ⁻¹` on which every centrally covariant `f`
  has traces adding up to `t f (i y)`.

If the induced space is zero, `k = 0` and `t = 0` work (`hasTraceOn_zero_of_subsingleton`).
Otherwise the proof runs as follows.

*The parameter.* Write `𝔞` for the split part of `P`, `𝔞_G` for the image of the central
split Lie algebra in it and `𝔞^G` for its orthogonal complement for the trace form
(`centralSplitOrthogonal`, of dimension `k = centralSplitRank`, with basis `e_l`). Then
`ν = ν_G + L(ν')` (`eq_centralSplitPart_add`), where `ν_G = centralSplitPart ν` is `ν`
composed with the projection onto `𝔞_G` along `𝔞^G`, `ν'_l = ν(e_l)`, and `L`
(`centralSplitExponentMap`) sends `z ∈ ℂ^k` to the exponent `H ↦ ∑_l z_l c_l(H)` built from
the coordinates `c_l` along `𝔞^G`. The exponents `L(z)` vanish on `𝔞_G`.

*Holomorphy.* The central character `χ⁻¹` is continuous (`continuous_of_centralScalar`), hence
so is `χ` restricted to the split component. Since `exp H`, for `H` in the central split Lie
algebra, acts on `π_{δ,ν}` by `e^{ν(H)}` (`centralCharacter_exp_lieSplitComponent`), and
`ν_G(H) = ν(H)` there, `e^{ν_G(H)} = χ(exp H)⁻¹`. The covariant clause of
`InducedTraceHolomorphyStatement`, at `ν₀ = ν_G`, gives for each `f` an entire function `T_f`
on the exponents vanishing on `𝔞_G` with `T_f(η)` the trace of `f` on `π_{δ, ν_G + η}`. Put
`t f = T_f ∘ L`. It is entire, and `t f ν'` is the trace on `π_{δ,ν}`.

*Imaginary points.* Let `η = L(i y)`. The exponent `ν_G + η` has real part `0` on every
element orthogonal to the central split Lie algebra: `ν_G` vanishes there
(`centralSplitPart_eq_zero`) and `η` is imaginary (`centralSplitExponentMap_I_mul_re`). So
`BasicImaginaryTemperedStatement` decomposes `π_{δ, ν_G + η}` into irreducible tempered
summands `σ_i` with a common central character `ω`, and gives traces `b_i` of `f` on the `σ_i`
whose sum is a trace of `f` on `π_{δ, ν_G + η}`, which is `T_f(η) = t f (i y)` by uniqueness of
traces (`hasTraceUnique`).

- If `ω = χ⁻¹`, each `σ_i` embeds isometrically and equivariantly in the induced
  representation, which is admissible by the admissibility clause of `InductionBasicStatement`
  at `harrisSimilitude D C`, so `σ_i` is admissible
  (`isAdmissible_of_linearIsometry`) and isometric to a `RealRepresentation Q_i`
  (`exists_realRepresentation_of_isIrreducible`). The central character of `Q_i` is `χ⁻¹`.
  `Q_i` is tempered: temperedness of `σ_i` does not depend on the Haar measure
  (`isTempered_iff_of_isHaarMeasure`), passes along the isometry
  (`IsTempered.of_linearIsometryEquiv`) and is temperedness of `Q_i` for `μ`
  (`isTempered_map_normOneZeroGroupEquiv_iff`). The traces `b_i` are traces on the `Q_i`
  (`hasTrace_of_hasTraceOn`).
- Otherwise `ω(z) ≠ χ(z)⁻¹` for some central `z = exp(H) · z₁` as above. On `exp H` the two
  agree: `exp H` acts on the induced representation by `e^{(ν_G + η)(H)} = e^{ν_G(H)} =
  χ(exp H)⁻¹`, and so on `σ_i` (`normalizedInductionRep_exp_lieSplitComponent`,
  `smul_of_injective_intertwining`). Hence `χ(z₁) ω(z₁) ≠ 1`. As `f(z₁ g) = χ(z₁) f(g)` and
  `z₁ ∈ ⁰G` acts on `σ_i` by `ω(z₁)`, every `b_i` is `0` (`HasTraceOn.eq_zero_of_covariant`).
  So `t f (i y) = 0`, and the empty family of representations works.

## The reduction

Let `P` be a `RealRepresentation D C` with central character `χ⁻¹` and `μ` a Haar measure on
the norm-one group. `P` is admissible (`isAdmissible_maximalCompact`) and irreducible, so it is
isometric to a `RealRepresentation P'` whose space lies in the universe `max w h` of the
representations in `CharacterExpansionTraceStatement`. The central character of `P'` is
`χ⁻¹`, and admissibility of `P'` gives the admissibility `IsAdmissibleLC` that the character
expansion asks for: every space of intertwiners `intertwinersLC` lies in the
finite-dimensional space `Langlands.Archimedean.intertwiners`.

`CharacterExpansionTraceStatement`, for the restriction of `χ` to the split component and the
central character `χ⁻¹`, gives integers `a_j` and basic data `(P_j, δ_j, ν_j)` whose induced
representations have central character `χ⁻¹`, such that for every test function `f` there are
traces `t₀` of `f` on `P'` and `t_j` on the induced representations, on `⁰G` for the
pushforward of `μ`, with `t₀ = ∑_j a_j t_j`. Apply `exists_basicTraceFamily` to each
`(P_j, δ_j, ν_j)`; this gives the families `t j` and parameters `ν'_j` of
`HarrisAnalyticTraceExpansionStatement`, their holomorphy and the tempered representations at
imaginary points. For a centrally covariant `f` and a trace `c` of `f` on `P`, `c` is a trace
on `P'` on `⁰G` (`hasTraceOn_map_normOneZeroGroupEquiv_iff`,
`HasTraceOn.of_linearIsometryEquiv`), so `c = t₀` and `t_j = t j f ν'_j` by uniqueness of
traces (`hasTraceUnique`), and `c = ∑_j a_j · t j f ν'_j`.

## Tempered traces determine traces

`harrisTemperedTraceDetermination_of_generalTheory`: the same four premises imply
`HarrisTemperedTraceDeterminationStatement D C` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`. It composes
`harrisAnalyticTraceExpansionReduction` with `harrisTemperedTraceDeterminationReduction` of
`Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction`.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
  Invent. Math. 108 (1992), 653–665, printed p. 657, the paragraph before Theorem 1 that
  defines the integer `a(π_f)`. There Kottwitz considers the representations of `G(ℝ)` with the
  central and infinitesimal characters of the contragredient of the coefficient representation.
  Since this infinitesimal character is regular, the character of each such representation is
  an integral linear combination of characters of standard representations. He deduces that
  the traces of a pseudo-coefficient on these representations are integers. This is the
  expansion in standard characters that `HarrisAnalyticTraceExpansionStatement` records for
  the Harris group.
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
  réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990), 193–228. §5.1 (printed
  pp. 211–212) restates their Theorem 1 for compactly supported `K`-finite test functions;
  the text notes that Arthur used all compactly supported smooth functions. As a function of
  the parameter `ν`, the trace of such a function on the representation induced from `π ⊗ ν`
  is of Paley–Wiener type, in particular entire. §5.2 (printed p. 212) recalls, for `G` with
  compact centre, the theorem of Harish-Chandra and Zuckerman that the Grothendieck group of
  Harish-Chandra modules of finite length is generated over `ℤ` by the basic representations.
  It also recalls that the basic representations with nonzero coefficient in the expansion of
  an irreducible `π` have the infinitesimal character of `π`.

The Lean premises are wider than these sources. They concern smooth test functions covariant
under a central character, on groups whose centre need not be compact, such as the Harris
similitude group, and every irreducible admissible representation, with no regularity
condition. These wider trace identities enter only through the Library propositions
`CharacterExpansionTraceStatement`, `BasicImaginaryTemperedStatement`,
`InducedTraceHolomorphyStatement` and `InductionBasicStatement`; this module does not derive
them from the sources. The module's own deductions are the splitting of the parameter along
the central split Lie algebra and its trace-form orthogonal complement, the descent of the
tempered summands to the Harris realization, and the vanishing of covariant traces on summands
with another central character.
