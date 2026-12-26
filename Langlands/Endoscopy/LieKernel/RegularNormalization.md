# The normalization factors from the exponential comparisons

The module `Langlands.Endoscopy.LieKernel.RegularNormalization` proves
`RegularNormalization.normalization_of_inputs`: the proposition `NormalizationStatement` follows from
`RegularLocusStatement`, `AmbientExponentialExistsStatement` and
`OrbitMeasuresStatement` (all in `Langlands.Endoscopy.LieKernel`). The theorem is an
implication between these three propositions and the target; it uses no other input
beyond the proved `cartanExponentialExists` of `CartanExponentialProof`.

## Mathematical content

Let `P` be a kernel datum for a connected reductive group `G` over a nonarchimedean
local field `F` of characteristic zero, with coherent centralizer measures
`P.measures`.

* **The ambient factor.** The self-dual measure `P.dx` of the invariant pairing is an
  additive Haar measure (`isAddHaarMeasure_selfDualMeasure` for the self-dual
  bicharacter `pairingCharacter`). `AmbientExponentialExistsStatement` gives a unique
  `a > 0` with `AmbientExponential G (a • P.dx) P.dg`. This `a` is the ambient factor
  of every normalization, which proves the uniqueness of `a`.
* **A reference system of torus scale one.** `OrbitMeasuresStatement`, applied to the
  pairing of `P` and to `P.dg`, supplies coherent orbit measures `m` such that the
  self-dual measure `P.dZ x` of the restricted pairing is an additive Haar measure on
  `Cartan G x` and `CartanExponential G x (P.dZ x) (m x).dh` holds at every regular `x`.
* **The toral factor.** On the closed subgroup `torus G x` both `(P.measures x).dh` and
  `(m x).dh` are Haar measures, so `(P.measures x).dh = c(x) • (m x).dh` for a unique
  `c(x) > 0` (`torus_ratio`, uniqueness of Haar measure on the locally compact second
  countable group `torus G x`). The scaling clause of `cartanExponentialExists` then
  gives `CartanExponential G x (c(x) • P.dZ x) (P.measures x).dh`, so the factor
  `b(x) = c(x)` (and `b = 1` off the regular locus) defines a normalization.
* **Uniqueness of `b`.** If a normalization `N` has toral factor `N.b x`, then
  `N.b x • P.dZ x` and `c(x) • P.dZ x` are additive Haar measures exponentially
  related to the same group measure `(P.measures x).dh`. The first clause of
  `cartanExponentialExists` (the additive partner is unique) makes them equal, and
  evaluation on a set of finite nonzero `P.dZ x`-mass (`cartan_test`) gives
  `N.b x = c(x)`. Hence every normalization has toral factor `c` on the regular locus.
* **Constancy on torus classes.** If conjugation by `g` carries `torus G x` to
  `torus G y`, coherence of `P.measures` and of `m` gives
  `c(x) • ν = c(y) • ν` for the pushforward `ν` of `(m y).dh` to the rational points.
  This pushforward has a set of finite nonzero mass, the image of a compact
  neighbourhood of the identity (`torus_test`), so `c(x) = c(y)`.
* **Local constancy.** By the last clause of `RegularLocusStatement`, every point `y`
  near a regular `x` is regular and some rational point carries `torus G x` to
  `torus G y`; the previous step gives `N.b y = N.b x`.

## Helper results

* `smul_cancel`: two multiples of one measure agree only if the factors agree, provided
  some set has finite nonzero mass.
* `torus_ratio`, `torus_test`: Haar measures on a closed subgroup `torus G x` are
  proportional with a positive factor, and their pushforwards to the rational points
  have a set of finite nonzero mass.
* `cartan_test`, `cartan_smul`: on `Cartan G x` there is a set of finite nonzero mass
  for every additive Haar measure, and positive finite multiples of additive Haar
  measures are additive Haar measures.
* `conj_aemeasurable`: conjugation by a rational point is measurable on `torus G x`,
  which is needed to move scalars through the pushforwards in the coherence condition.
