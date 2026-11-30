# Arthur's norm-one family estimate on sets of truncation parameters: proof

**Sources.** J. Arthur, *An introduction to the trace formula* (2005),
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Proposition 13.2(b), (13.5)–(13.6),
and the outline of its proof, printed pp. 71–73 (PDF pp. 83–85); J. Arthur, *A trace formula for
reductive groups II* (1980), `arthur-1980-trace-formula-reductive-groups-II`, Lemma 1.4 and its
proof, printed pp. 95–97 (PDF pp. 10–12); J. Arthur, *A trace formula for reductive groups I*
(1978), `arthur-1978-trace-formula-reductive-groups-I`, Lemma 5.1, printed p. 936 (PDF p. 26),
for the comparison with Arthur's proof below.

`Langlands.Global.ArthurTruncation.normOneFamilyEstimateOn` proves
`Langlands.Global.ArthurTruncation.NormOneFamilyEstimateOnStatement` (module
`Langlands.Global.ArthurNormOneFamilyEstimateOnStatement`).

## Statement

Let `G` be connected reductive over a number field `F`, `i` a maximal split torus, `ν` a generic
cocharacter, `D` reflection data, `K` a subgroup with
`IsIwasawaCompact (Standard.parabolicHom i ν ∅) K`, `hρ` the comparison of real characters, `At`
an embedded Lie atlas on `G(F∞)¹` and `ρ` a closed matrix realization in `GL_N` with `N > 0`.
There is a threshold `c` such that for every set `U` of truncation parameters on which each simple
root has bounded absolute value, `IsNormOneFamilyEstimateOn At hG hi D hK hρ ρ U c` holds: for
each compatible Siegel set, each pair of positive exponents and each open compact finite level
there are one differentiability order, one finite set of differential words and one constant for
which the estimate (13.5)–(13.6) holds at every `T ∈ U` with `β(T) > c` for all simple relative
roots `β`.

## Proof

After introducing the data, the theorem is `exists_isNormOneFamilyEstimate_on` of
`Langlands.Global.ArthurNormOneFamilyEstimateProof`, whose conclusion is the body of the
statement. The Markdown of that module describes the argument. The threshold comes from the sigma
expansion of the truncation (`arthurTruncationSigmaExpansion`) for a Siegel covering, before `U`
is given. In this proof the dependence on `T` of the remaining constants is confined to the bounds
for the torus component in the sigma region: `sigmaTorusRegion_bounds_on`
(`Langlands.Global.ArthurSigmaTorusBounds`) gives them uniformly for `T ∈ U` from the bounds on the
simple roots, `alternatingConstantTerm_familyDecay_on`
(`Langlands.Global.ArthurAlternatingConstantTermFamilyDecay`) turns them into a common word length
and constant for the alternating constant terms, and
`exists_sigmaCoset_representatives_familyBound_on` into a common bound for the summands of the
expansion. The sum over the cosets is then bounded by `siegelCosetSumDecay`, with
`rationalAdelicHeightSummability` and `arthurSiegelNormMinimality`: from termwise bounds over
distinct rational representatives it bounds the sum with an exponent and a constant that do not
involve the truncation parameter.

## Comparison with Arthur's proof

Arthur's proof of Lemma 1.4 (Arthur 1980, printed pp. 95–97; Arthur 2005, printed pp. 71–73) is
for one fixed truncation parameter. It combines the decay of the alternating constant terms on the
sigma region, which rests on the torus bounds, with a separate bound for the sum over
`δ ∈ P₁(F) \ G(F)` of the shifted cutoff `τ̂₁(H₀(δx) − T)`, obtained from Arthur 1978, Lemma 5.1
(printed p. 936); its constant is written `c_T` in Arthur 2005, p. 73. Here the bounds on the
simple roots over `U` give common termwise estimates, and in place of that counting bound the sum
over distinct rational representatives is bounded by rational adelic height summability and Siegel
norm minimality, with a summation constant independent of the truncation parameter.
