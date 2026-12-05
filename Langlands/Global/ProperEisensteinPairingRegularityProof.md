# Norm-one pairing regularity for proper Eisenstein orthogonality

Module `Langlands.Global.ProperEisensteinPairingRegularityProof`. The theorem
`Langlands.Global.properEisensteinPairingRegularity` proves
`Langlands.Global.ProperEisensteinPairingRegularityStatement`, stated in
`Langlands.Global.AdelicProperEisensteinOrthogonalityReduction`, without further
hypotheses.

## The statement

Let `F` be a number field and `G` an affine group scheme over `Spec F`, locally
of finite type, with a standard parabolic family `fam`. Let `P` be a standard
index with `P ≠ fam.top`, so `fam.P P` is a proper standard parabolic. Let `K` be
a maximal compact subgroup of `G(𝔸)` with Iwasawa coverage (`IsIwasawaCompact`)
for both the minimal standard parabolic `fam.p fam.bot` and `fam.p P`, and
positively compatible with the torus `fam.T` (`IsPositiveTorusCompatible`). Let `rho` be a
closed matrix embedding with `0 < N`, with smooth structure `hsmooth` and adelic
differential commutator `hcalc`. Let `φ` be a square-integrable inducing form
along `fam.p P` and `ψ` one along the full parabolic `fam.p fam.top`, that is,
a square-integrable automorphic form on `G(𝔸)`. The statement further takes a
parabolic root presentation `r` of `fam.p P` with finite relative Weyl group,
for which `fam.A P` and the torus of `r` are split. It also takes a function `E`
of the complex character parameter `λ` of `fam.P P` and the adelic point,
together with a parameter set `D` that contains every imaginary parameter
(`Set.range (imaginaryParameter F (fam.P P)) ⊆ D`).

- For each adelic point `g`, the function `λ ↦ E λ g` satisfies
  `IsMeromorphicInCoordinatesOn` with domain `D`. The complex parameter space is
  finite-dimensional. For every complex linear isomorphism `e : ℂⁿ ≃ X` onto the
  parameter space `X`, the composite with `e` is meromorphic on all of `ℂⁿ` in the
  sense of `IsMeromorphicOn` (Bernstein–Lapid §3.1), and `e⁻¹(D)` is an open dense
  set on which it is holomorphic. So `D` is one open dense domain
  of holomorphy, common to all `g`, that contains the whole imaginary axis.
- For some `R`, `E λ` equals the Eisenstein series `hKP.eisensteinSeries φ λ` at
  every `R`-regular parameter `λ` (`r.IsRegularParameter hA hT R λ`). This means
  `R < B(Re λ|_A, α)` for every root `α` of `fam.A P` in the unipotent radical,
  where `B` is the positive definite form induced from the presentation's maximal
  split torus.

For every real linear equivalence `e : ℝⁿ ≃ relativeParameterSpace` it gives
smooth rational functions `f x` (for `x ∈ ℝⁿ`) and `g` in
`FinitePlotSmoothRationalFunctions F G` such that:

- `g` evaluates to `ψ`, and `f x` evaluates to `E` at the imaginary parameter
  with relative coordinate `e x`;
- for every `x` and all `u`, `v` in the enveloping algebra, the product of the
  norm-one slices (`normOnePairingSlice 1`) of `act u (f x)` and of the
  conjugate of `act v g` is integrable for `normOneRationalQuotientHaarMeasure`,
  where `act` is `adelicEnvelopingAction F G hsmooth hcalc`;
- the scalar pairing `x ↦ ∫ q, p (f x) q * star (p g q)` over the norm-one
  quotient is continuous in `x`.

## Proof

The Lean term is

```lean
properEisensteinPairingRegularity_of_continuation eisensteinMeromorphicContinuation
  eisensteinUnitaryExponent
```

It applies three Library theorems.

- `properEisensteinPairingRegularity_of_continuation`, in
  `Langlands.Global.AdelicTopSquareIntegrableSiegelDecayProof`, proves
  `ProperEisensteinPairingRegularityFromContinuationStatement`. This is the
  implication `EisensteinMeromorphicContinuationStatement.{0} →
  EisensteinUnitaryExponentStatement → ProperEisensteinPairingRegularityStatement`.
  Its proof applies `properEisensteinPairingRegularityReduction` (module
  `Langlands.Global.AdelicProperEisensteinPairingRegularity`) to
  `topSquareIntegrableNormOneSiegelDecay`. That theorem gives rapid
  logarithmic decay of a full-group square-integrable form on norm-one Siegel
  sets.
- `eisensteinMeromorphicContinuation`, in
  `Langlands.Global.AdelicEisensteinContinuationProof`, proves
  `EisensteinMeromorphicContinuationStatement` without hypotheses. It is
  universe-polymorphic, and the term uses its instance at universe `0`.
  It gives the meromorphic continuation of Eisenstein series with values in
  the Fréchet spaces of functions of uniform moderate growth (Bernstein–Lapid,
  Theorem 2.3 (1), in the form of the Corollary of §8.6).
- `eisensteinUnitaryExponent`, in
  `Langlands.Global.AdelicEisensteinUnitaryExponentProof`, proves
  `EisensteinUnitaryExponentStatement` without hypotheses. It gives subunitary
  shift equations of one common degree for the constant terms of Eisenstein
  series of square-integrable inducing forms at unitary parameters in a compact
  set (Lapid 2011, Proposition 4, (13) and Lemma 6; Delorme 2023,
  (4.2)–(4.4)).

The two hypothesis-free theorems discharge the two premises of the implication,
which then yields the target statement.

Inside `properEisensteinPairingRegularityReduction`, Fréchet continuation and
the subunitary exponents enter through `eisensteinDerivativeTemperedness`, which
gives smooth rational representatives of the Eisenstein family on the imaginary
axis. They are continuous in the parameter at each adelic point, because each
`E(·, g)` is holomorphic on `D`, which contains the imaginary axis
(`ChamberDecay.continuous_imaginary_of_isMeromorphic`). Their derivatives are
bounded on norm-one Siegel
sets by the square root of the modulus times a power of the logarithmic height,
uniformly on compact parameter sets. By `normOneSiegelDerivativeDecay`, the positive split-centre
invariance of the test passes the decay of `topSquareIntegrableNormOneSiegelDecay`
to all its derivatives: they are bounded by the same square root of the modulus
divided by any power of the logarithmic height. Norm-one Siegel integration then gives integrability of
every paired product of derivatives. A common integrable majorant on compact
parameter sets gives continuity of the scalar pairing.
[Reduction page](AdelicProperEisensteinPairingRegularity.md) ·
[Test decay page](AdelicTopSquareIntegrableSiegelDecayProof.md)

## Relation to the source

Patrick Delorme, *On the spectral theorem of Langlands*, Advances in
Mathematics **426** (2023), 109107, §4.2, (4.6) (pp. 17–18), shows that for a
proper parabolic `P ≠ G` the Eisenstein series `E_P(·, φ, λ)` with
`φ ∈ 𝒜²_P(G)` and `λ ∈ i𝔞_P*` is orthogonal to every `ψ ∈ 𝒜²(G)`. The
argument studies the integral `I(λ)` over `[G]¹` of the Eisenstein series
against the conjugate of `ψ`. It obtains the continuity of `I` in `λ` from the
uniform temperedness of Eisenstein series (Proposition 4.1). It then moves an
element of the centre of the enveloping algebra from the Eisenstein series to
`ψ` by taking adjoints. The statement proved here supplies these two analytic
inputs in the Library's coordinates. The paired enveloping translates are
integrable on the norm-one quotient, which justifies the adjoint step. The
pairing is continuous in relative imaginary coordinates. The page
`AdelicProperEisensteinOrthogonalityReduction.md` describes how
`properEisensteinOrthogonalityReduction` uses this statement to conclude the
orthogonality. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)

The source locator is (4.6) and the paragraph after it, pp. 17–18 of the
published PDF registered as `delorme-2023-spectral-theorem-langlands`.
