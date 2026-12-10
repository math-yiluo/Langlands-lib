# Class weights of a division point and a unitary point with matched measures

The module `Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryClassWeights` takes one measure
`μF` on the common twisted centralizer `C_δ` of a regular twisted norm fibre of the Harris
division group and compares two class weights built from it:

- the weight of the quadratic idèle norm class of a norm-one point `x` of the fibre
  (`divisionNormOneFibreClassWeight`, module `HarrisClozelNormOneFibreClasses`), and
- the weight of the Gram class of a unit `x_u` of `𝔸_E ⊗_E A` (`unitaryGramClassWeight`, module
  `HarrisClozelUnitaryGramClassWeights`).

It writes each weight as an orbital integral on the group over `ℚ`: a twisted orbital integral in
`G_ℚ(𝔸_ℚ)` on the division side and an orbital integral in `G₀(𝔸_ℚ)` on the unitary side. Both
integrals use the centralizer measures that the module `HarrisClozelDivisionUnitaryCentralizerMeasures`
builds from `μF`. With the matching theorem `divisionUnitaryOrbital_matching` (module
`HarrisClozelDivisionUnitaryMatching`) at scale `s = 1`, it then derives the identity of the two
weights for one pair of points whose local tests match at each place of a finite set.

## Setting

- `D : CentralSimpleUnitaryData E F A n` is a CM datum: `E` is totally real, `F/E` is a totally
  complex quadratic extension, and `A` is a central division algebra over `F` (a `DivisionRing`,
  finite-dimensional and central over `F`) with compatible `ℚ`-algebra structures. `hG₀` says that
  `G₀ = D.rationalUnitaryGroupScheme` is connected reductive, and `hG` that `G_d` is connected
  reductive.
- `G_d = divisionGroup` is the unit group of `A` over `F`, with adelic points `G_d(𝔸_F)`, twist
  `θ = divisionAdelicInvolution D` and norm-one subgroup `N_d = normOneSubgroup F G_d`.
  `TwistedOrbit θc g` is the twisted orbit of `g ∈ G_d(𝔸_F)` under the continuous form
  `θc = divisionAdelicInvolutionContinuous D` of `θ`.
- `G_ℚ = divisionRationalGroup D` is the unit group of `A` over `ℚ`, with twist
  `θ_ℚ = divisionRationalAdelicTwist D` on `G_ℚ(𝔸_ℚ)`, and
  `e = divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)`.
- `N₀ = normOneSubgroup ℚ G₀`, `H₀ = G₀(𝔸_ℚ)`, and `unitaryNormOneHomeo D _ hG₀ : N₀ ≃ H₀` is the
  inclusion (module `HarrisClozelUnitaryNormOneFull`). `ι₀ = unitaryNormOneEquiv D _ hG₀`
  identifies `N₀` with the unitary units of `𝔸_E ⊗_E A`.
- `δ ∈ Aˣ`, `a = D.involution.twistedNorm δ`, and `1 ⊗ a` its image in `(𝔸_E ⊗_E A)ˣ`. The
  instance `Fact (IsRegular F A a)` says that `a` is regular.
  `C_δ = divisionNormOneFibreCentralizer D δ` is the Library's common twisted centralizer in `N_d`
  of the points of the fibre of `δ`.
- A point `x ∈ N_d` lies on the fibre of `δ` (hypothesis `hx`) if the twisted norm of its
  coordinates in `(𝔸_E ⊗_E A)ˣ`, for the base change of the involution of `D` to `𝔸_E`, equals
  the twisted norm of `1 ⊗ δ`.
- `p` is a point of `rationalNormOneSubgroup ℚ G₀` whose unitary coordinates are `a` (hypothesis
  `hp`).
- For a point `x`, its centralizer is the twisted centralizer `{c | c⁻¹ x θ(c) = x}` for the
  relevant twist (the identity twist on the unitary side).
- `r = divisionPositiveCentreRank F A` is the rank of the positive centre of `G_d`, and
  `c = divisionRationalHaarScalar D` is the constant with `e_* haar = c · haar` (module
  `HarrisClozelDivisionRationalOrbital`).
- `canonicalNormOneTest F G_d hG φ` is the average of `φ : C_c(G_d(𝔸_F), ℂ)` over the positive
  centre, a function on `N_d` (module `HarrisClozelDivisionNormOneFull`).
  `canonicalNormOneAverage ℚ G₀ hG₀ f` is the corresponding average of `f : H₀ → ℂ`, a function on
  `N₀`.
- `divisionRationalFibreCentralizerMeasure D δ hG x hx μF` (a measure on the centralizer of
  `e x` in `G_ℚ(𝔸_ℚ)`) and `unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp x_u hx' μF` (a
  measure on the centralizer of `x'` in `H₀`) are the centralizer measures built from `μF` in the
  module `HarrisClozelDivisionUnitaryCentralizerMeasures`.

## Definition

`unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp m` is the image of a measure `m` on `C_δ`
under `divisionUnitaryCentralizerEquiv D hG₀ δ hG p hp`, a measure on the centralizer of `p` in
`N₀`. The unitary class weights below are taken for this measure.

## Results

Instances:

- `isHaarMeasure_unitaryPrincipalCentralizerMeasure`,
  `isMulRightInvariant_unitaryPrincipalCentralizerMeasure`: if `μF` is a right-invariant Haar
  measure, then `unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF` is a Haar measure and is
  right invariant.
- `isHaarMeasure_divisionRationalFibreCentralizerMeasure`,
  `isMulRightInvariant_divisionRationalFibreCentralizerMeasure`: if `μF` is a right-invariant
  Haar measure, then `divisionRationalFibreCentralizerMeasure D δ hG x hx μF` is a Haar measure
  and is right invariant.
- `isHaarMeasure_unitaryRationalFibreCentralizerMeasure`,
  `isMulRightInvariant_unitaryRationalFibreCentralizerMeasure`: the same for
  `unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp x_u hx' μF`.
- `regular_divisionRationalFibreCentralizerMeasure`,
  `regular_unitaryRationalFibreCentralizerMeasure`: if `μF` is regular, so are the two rational
  centralizer measures.

Theorems:

- `divisionNormOneFibreClassWeight_eq_rational`: let `μF` be a regular right-invariant Haar
  measure on `C_δ`, `νF` a quotient measure compatible with Haar measure on `N_d` and `μF`,
  `φ ∈ C_c(G_d(𝔸_F), ℂ)`, and `x ∈ N_d` a point of the fibre of `δ` (hypothesis `hx`) whose
  twisted orbit `TwistedOrbit θc x` is closed. Let `νQ` be a
  quotient measure compatible with Haar measure on `G_ℚ(𝔸_ℚ)` and
  `divisionRationalFibreCentralizerMeasure D δ hG x hx μF`. Then
  `divisionNormOneFibreClassWeight D δ νF (canonicalNormOneTest F G_d hG φ)
  (divisionNormOneFibreClass D δ x hx) = 2^r · c · TO_{θ_ℚ}(e x, νQ, φ ∘ e⁻¹)`.
- `unitaryGramClassWeight_eq_rational`: let `μF` be a right-invariant Haar measure on `C_δ`,
  `f : H₀ → ℂ`, and `x' ∈ N₀` with `ι₀ x' = x_u⁻¹ (1 ⊗ a) x_u` (hypothesis `hx'`). Let `νU` be a
  quotient measure compatible with Haar measure on `N₀` and
  `unitaryAdelicCentralizerMeasure D hG₀ δ x_u hp hx' (unitaryPrincipalCentralizerMeasure D hG₀ δ
  hG hp μF)`, and `ν'` a quotient measure compatible with Haar measure on `H₀` and
  `unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp x_u hx' μF`. Then the weight
  `unitaryGramClassWeight D hG₀ δ hp (unitaryPrincipalCentralizerMeasure D hG₀ δ hG hp μF)
  (canonicalNormOneAverage ℚ G₀ hG₀ f)` of the Gram class of `x_u` is the orbital integral
  `O(x', ν', f)` of `f` at the image of `x'` in `H₀`.
- `divisionUnitaryClassWeight_matching`: assume that Haar measure on `G_ℚ(𝔸_ℚ)` and on `H₀` is
  right invariant, and take `μF`, `νF`, `x`, `hx`, the closed orbit, `x_u`, `x'`, `hx'` and `νU`
  as above. Let `NE : AdelicHaarFactors ℚ G_ℚ (divisionGoodLevels D) S` and
  `NF : AdelicHaarFactors ℚ G₀ (unitaryGoodLevels D) S` be local Haar factors, and `T ⊇ S` a
  finite set of places with
  `IsDivisionUnitaryTail D (e x) x' (divisionUnitaryConjugator D x_u) T` (module
  `HarrisClozelDivisionUnitaryTail`). Let `φT`, `fT` be local functions satisfying
  `IsPlaceFibreMatching` at every place of `T` for `NE.localMeasure`, `NF.localMeasure` and the
  points `e x`, `x'`, `divisionUnitaryConjugator D x_u`. Suppose that `φ ∘ e⁻¹` and `f` are
  restricted tensor products of `φT`, `fT` and the good level indicators outside `T`
  (`IsAdelicFactorization`). Then
  `NF.scalar · W_d = 2^r · c · NE.scalar · W_u`, where `W_d` is the class weight of the first
  theorem and `W_u` that of the second.

## Proofs

- Instances. Haar measures, right invariance and regularity are preserved by images under
  topological group isomorphisms (`ContinuousMulEquiv.isHaarMeasure_map`, `isMulRightInvariant_map`,
  `Measure.Regular.map`) and by transport along an equality of subgroups
  (`transportOrbitSubgroupMeasure_isHaarMeasure`, `_isMulRightInvariant`, `_regular`).
- `divisionNormOneFibreClassWeight_eq_rational`. `divisionNormOneFibreClassWeight_class` gives the
  weight as the fibre orbital integral at `x`. `exists_divisionFibreAdelicMeasures` supplies a
  regular right-invariant Haar measure `μC` on the centralizer of `x` in `G_d(𝔸_F)`, the image of
  the transported `μF` under `divisionNormOneCentralizerEquiv`, together with a compatible
  quotient measure `νG`. The closed orbit gives integrability
  (`integrable_divisionTwistedOrbitFunction_of_isClosed`). Then
  `twistedOrbitalIntegral_eq_divisionCanonicalNormOne` (factor `2^{-r}`) and
  `twistedOrbitalIntegral_eq_divisionRationalAdelicEquiv` (factor `c`, for the image of `μC`,
  which is `divisionRationalFibreCentralizerMeasure D δ hG x hx μF`) give the identity.
- `unitaryGramClassWeight_eq_rational`. `unitaryGramClassWeight_class` and
  `unitaryAdelicOrbitalIntegral_eq` give the weight as the orbital integral at `x'` in `N₀` for
  `νU`. `twistedOrbitalIntegral_unitaryNormOneAverage` with
  `M = unitaryRationalFibreCentralizerMeasure D hG₀ δ hG hp x_u hx' μF` (its defining image
  measure) turns it into `O(x', ν', f)`.
- `divisionUnitaryClassWeight_matching`. Quotient measures `νQ` and `ν'` exist by
  `compatibleMeasureExists`, since both centralizers are closed and both rational measures are
  regular right-invariant Haar measures. `map_adelicFibreCentralizerEquiv_divisionRationalFibreCentralizerMeasure`
  gives the hypothesis `hM` of `divisionUnitaryOrbital_matching` with `s = 1`, using the
  hypotheses `divisionRationalAdelicEquiv_mul_twist_of_fibre` and `map_unitaryNormOneHomeo_eq_conj`
  for `y = e x`, `y' = x'`, `g = divisionUnitaryConjugator D x_u`. The matching identity
  `NF.scalar · TO_{θ_ℚ}(e x, νQ, φ ∘ e⁻¹) = NE.scalar · O(x', ν', f)`, multiplied by `2^r · c`,
  combines with the two normal forms.

## Scope

- The matching theorem compares one pair of points. Its hypothesis `IsPlaceFibreMatching` is a
  matching of individual local orbital integrals at the places of `T`. This module does not
  derive it from a stable matching of local functions.
- Sums of class weights over classes, and the choice of the pair `(x, x_u)` from rational data,
  are not treated.
- Closedness of the twisted orbit of `x` is a hypothesis of the division normal form and of the
  matching theorem.

## Origin

In Clozel (1991, §4.3, printed p. 124), (4.10) is a sum over the adelic twisted conjugacy
classes with a given regular elliptic stable norm, weighted by an obstruction pairing, and
(4.11) factors it as a leading obstruction pairing times a product over places of local sums
with pairing weights. Formula (4.14) (printed p. 125) defines the stable twisted orbital
integral at a norm as the sum of the twisted orbital integrals with that stable norm. In §4.4,
(4.15) (printed p. 125) associates local functions on the two groups: (i) compares stable local
orbital integrals at corresponding regular norms, with vanishing on the unitary side outside
the image of the norm, and (ii) requires vanishing of the twisted side at norms without unitary
representatives. Clozel's comparisons are thus between stable sums, not individual orbital
integrals.

This module brings the two class weights of the Library's fibre decomposition to the form of
orbital integrals over `ℚ`. On the division side the averaging over the positive centre
contributes the factor `2^r`, and the restriction of scalars to `ℚ` the Haar constant `c`. The
identity of `divisionUnitaryClassWeight_matching` concerns one supplied pair of points. It
follows from these normal forms, the Haar transports of the module
`HarrisClozelDivisionUnitaryCentralizerMeasures` (centralizer scale one) and the Library
theorem `divisionUnitaryOrbital_matching`, under the individual local matching premise
`IsPlaceFibreMatching` at the places of `T`. It is not derived from the stable association
(4.15).
