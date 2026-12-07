# The characteristic-to-regularized truncation estimate (Delorme 2023, Theorem 7.1)

`Langlands.Global.eisensteinTemperedTruncationEstimate` proves
`EisensteinTemperedTruncationEstimateStatement`, the Library's formulation of Delorme's
Theorem 7.1 in the module `Langlands.Global.AdelicEisensteinTemperedTruncationEstimate`.

Its quantifier order is as follows. For every standard parabolic family of an affine group
scheme over a number field that is locally of finite type, the statement chooses, before any
form or spectral parameter, the following data.

- One reference compact \(K\): a maximal compact subgroup with Iwasawa coverage for the
  minimal parabolic, maximal compact inverse images in every standard Levi factor, and the
  positive-torus compatibility.
- Siegel compact factors with compact subgroup \(K\), satisfying the rational coverings (7.1).
- A base point \(T_0\) whose characteristic regions cover the norm-one quotient as the
  truncation vector varies.
- Positive Haar factors `vol`.

It does not assert the estimate for other such choices.

For these data, take a closed matrix embedding with its smoothness and differential-commutator
data, any standard parabolic \(P\) (the full group included), a logarithmically
square-integrable automorphic test form \(\Phi\) and a square-integrable inducing form \(\varphi\)
of \(P\). Assume that the inclusion of the parabolic of \(P\) is a closed immersion, that \(K\)
has Iwasawa coverage for \(P\), and take a root presentation of \(P\) with the monomorphism,
finiteness and split-torus hypotheses listed in the statement. Take a family \(E\) whose scalar
evaluations are meromorphic in linear coordinates with domain of holomorphy a set \(D_E\)
containing every imaginary parameter, and which equals the Eisenstein series of \(\varphi\) at the regular parameters beyond
some bound. Take real, complex, truncation and central coordinate charts, the complex chart
sending the imaginary slice of \(x\) to \(i e(x)\). Then there are:

- a regularity threshold \(R>0\), affine exponent labels and pairing expansions;
- for each regular truncation vector \(T\) and positive central translate \(Z\), a function
  \(\omega^T_{P_0}\) holomorphic on an open set containing the imaginary coordinates.

On an open dense generic region of the imaginary coordinates, the expansions are weak
constant-term pairing expansions of \((E,\Phi)\) with the given labels, and \(\omega^T_{P_0}\)
equals the regularized pairing built from them. For every sector margin \(\delta>0\) and bounded
set of imaginary coordinates there are \(B,\epsilon>0\) and \(k\) with the following property. For
every regular \(T\) in the sector, every \(Z\) and every parameter in the set, the characteristic
truncated integrand is integrable on the truncation region. The characteristic truncated
pairing \(\Omega^T_{P_0}\) differs from \(\omega^T_{P_0}\) by at most
\(B e^{-\epsilon\|T\|}(1+\|Z\|^k)\). The statement's Markdown lists every hypothesis and conjunct.

## Proof

The proof is the single application

```lean
eisensteinTemperedTruncationEstimate_of_uniformAsymptotics
  localTruncatedEisensteinFamilyUniformAsymptotics
```

of two Library theorems.

- `localTruncatedEisensteinFamilyUniformAsymptotics` (module
  `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof`) proves
  `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. That statement gives one maximal
  compact subgroup in good position, and two properties of truncated Eisenstein families on
  the norm-one rational quotient. First, Lapid's Proposition 1 holds uniformly on compact sets of
  imaginary parameter pairs with equal central components: beyond a cone threshold both
  truncations are square integrable, and the inner product differs from the main term by an
  exponentially decreasing error wherever all coroot denominators of the main term are nonzero.
  Second, truncated holomorphic families are jointly almost everywhere strongly measurable, with
  fibrewise \(L^2\) bounds uniform on compact sets of spectral parameters.
- `eisensteinTemperedTruncationEstimate_of_uniformAsymptotics` (module
  `Langlands.Global.AdelicEisensteinTruncationSourceAssembly`) derives
  `EisensteinTemperedTruncationEstimateStatement` from that statement in two steps.
  1. `eisensteinTruncationImaginaryInputs_of_uniformAsymptotics` turns the asymptotics into the
     local inner product formula for wave packets, `LocalWavePacketInnerProductStatement`. It
     uses the truncation projection property and the standard packet limit. From that formula it
     obtains three statements: the weak Bruhat constant-term formula
     `EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3)), continuation of Eisenstein
     series with a domain of holomorphy containing the imaginary axis
     (`EisensteinImaginaryContinuationStatement`), and Siegel decay of wave packets
     (`WavePacketSiegelDecayStatement`).
  2. `eisensteinTemperedTruncationEstimateFromAnalyticInputs` concludes from those three
     statements. First `eisensteinTruncationSourceAssembly` derives the four source conditions
     of the truncation induction: the sliced weak-remainder orthogonality (using the Library's
     proof `properEisensteinNormOneOrthogonality` of Delorme (4.6)), the characteristic-shell
     bounds, weak remainder data on the minimal shell, and the vanishing of tested wave-packet
     pairings on an open dense set. Then the rank induction
     `eisensteinTemperedTruncationEstimateReduction` takes the weak Bruhat formula, imaginary
     continuation, `properEisensteinNormOneOrthogonality` and the four conditions.

The Markdown pages of those modules describe each step. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Source

P. Delorme, [*On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107),
Advances in Mathematics 426 (2023), 109107, Theorem 7.1 (journal pp. 25–26), with its proof
through Lemmas 7.2–7.7 (pp. 26–32). The analytic inputs are (4.3) (p. 16) and (4.6)
(pp. 17–18). The local inner product formula follows E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), Propositions 1–2
(pp. 313–314). The Lean proof follows the Library's reductions rather than Delorme's text
line by line.
