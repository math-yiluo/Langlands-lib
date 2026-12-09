# The diagonal torus and the restricted Harris summand on the identity component

`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentData`

## Setting

`D : CentralSimpleUnitaryData E F A n` and `C : HarrisSignatureCharts ...` give the Harris
similitude group `G = D.rationalInvolution.Points ℝ` with its linear real reductive structure
`harrisSimilitude D C`, whose ambient algebra is `SimilitudeAmbient A = (ℝ ⊗[ℚ] A) × ℝ`. Its
identity component `G⁰` carries the structure `R° = (harrisSimilitude D C).identityComponent`
(Wallach 1988, 2.1.1, p. 42). The module
`Langlands.Representation.RealReductive.Bridge.SimilitudeIdentityComponent` proves that `R°` is
of inner type (`isInnerType_harrisIdentityComponent`), that its group `⁰G°` is connected
(`connectedSpace_harrisIdentityComponent_zeroGroup`) and identifies `⁰G°` with the
multiplier-one group `H = ker ν` as topological groups (`harrisIdentityComponentZeroGroupEquiv`).
`S° = R°.zeroReductive (isInnerType_harrisIdentityComponent D C)` is the real reductive
structure on `⁰G°`.

This file defines the objects to which Harish-Chandra's compact Cartan character formula, in
the form stated for an inner-type group with connected `⁰G` on its group `⁰G`, is applied for
`R°`. All of them are internal constructions from Library notions.

## The diagonal torus

- `harrisAmbientMatrices D C : SimilitudeAmbient A →ₐ[ℝ] (I → Matrix (Fin n) (Fin n) ℂ)` is
  the real matrix splitting `D.realMatrixEquiv C` applied to the first coordinate. The
  matrices `pointMatrices D C g` of a point `g` of `G`, used by the Harris character formulas,
  are the same splitting applied to the element of `ℝ ⊗[ℚ] A` underlying `g`, and the complex
  chart `D.complexLieChartEquiv C` of the Lie algebra is built from the same splitting
  (`complexLieChartEquiv_tmul`).
- `harrisIdentityComponentTorus D C : LieSubalgebra ℝ S°.lieAlgebra` consists of the elements
  of the Lie algebra of `S°` whose matrices at every real place `τ` are diagonal. It is a Lie
  subalgebra because `harrisAmbientMatrices` is an algebra homomorphism, the bracket is the
  commutator, and diagonal matrices commute. It is meant as the Lie algebra of the diagonal
  torus `∏_τ U(1)^n` of `H` at which `HarrisMultiplierOneCompactCartanCharacterStatement`
  evaluates characters. That it is a compact Cartan subalgebra of the Lie algebra of `S°` is
  part of `HarrisIdentityComponentTorusStatement`
  (`Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDescentStatement`);
  this file proves no property of it beyond being a Lie subalgebra.
- `IsHarrisTorusWeight D C lam lamH` says that a real-linear form `lam` on the diagonal torus is
  given by the coordinate weight `lamH : I → Fin n → ℝ`:
  `lam Y = Σ_{τ, c} lamH τ c · Y_{τ, c c}`, where `Y_{τ, c c}` is the `c`-th diagonal entry of
  the matrix of `Y` at `τ`. For `Y` with diagonal entries `i θ_{τ, c}` the value is
  `i Σ lamH τ c θ_{τ, c}`, which gives the identity
  `exp(lam Y) = exp(i Σ_{τ, c} lamH τ c θ_{τ, c})` on the Lie algebra. The coefficients
  `lamH τ c` are arbitrary reals, and `exp Y ↦ exp(lam Y)` is in general not a function on the
  torus: for the coefficient `1/2` in one coordinate and the element `Y` with `2πi` in that
  coordinate and `0` elsewhere, `exp Y = 1` but `exp(lam Y) = -1`. When the coordinate weight
  is integral, the map descends to the character `ξ` of the diagonal torus with
  `ξ(exp Y) = exp(lam Y)` (the convention of `IsCharacterDifferential`). Its value at a torus
  element is `∏_{τ, c} (e^{i θ_{τ, c}})^{lamH τ c}`, the monomial `harrisTorusCharacter lamH`
  at the diagonal entries of `pointMatrices`. In Harish-Chandra's formula this applies to the
  integral weights `w lamH - δ` of the numerator, not to the parameter `lamH` itself, whose
  coordinates lie in `(n - 1)/2 + ℤ`. The sum uses a `Fintype` instance on the
  real places `I = E →+* ℝ`.

## The restricted Harris summand

Let `P : RealRepresentation D C` be unitary on the norm-one section, with central character
`χ` (`KottwitzReal.HasCentralCharacter`), and let `S` be a subspace of its compact-finite
vectors stable under `K∞` and `𝔤`, with Hilbert closure `W = harrisSummandClosure P S`.

- `action_mem_harrisSummandClosure_of_mem_connectedComponentOfOne`: every `g ∈ G⁰` maps `W`
  into itself. Proof: the multiplier is positive on `G⁰`
  (`multiplier_pos_of_mem_connectedComponentOfOne`); with `r = √ν(g)` the element
  `k = (scalarPoint r)⁻¹ g` has multiplier one, so `P(k)` commutes with the orthogonal
  projection onto `W` (`harrisSummandClosure_projection`) and maps `W` into `W`; and
  `g = scalarCentral r · k`, where the central element acts by the scalar `χ(scalarCentral r)`.
- `harrisIdentityComponentRepresentation P hP hχ S hK hL : HilbertRepresentation G⁰` is the
  action of `G⁰` on `W` by the operators of `P` (`invariantSubmoduleRepresentation`), jointly
  continuous since `P` is.
- `harrisIdentityComponentZeroRepresentation P hP hχ S hK hL` is its restriction to the
  subgroup `⁰G°` of `G⁰`, on the same space.

## The Haar measure on `⁰G°`

The groups `H` and `⁰G°` carry their Borel σ-algebras (local instances of this file).

- `harrisIdentityComponentZeroMeasure D C μ` is, for a measure `μ` on the norm-one section
  `normOne σ`, the image under `⁰G° ≃ H` of the restriction `μ.comap (harrisMultiplierOneInclusion D)`
  of `μ` to its open subgroup `H`.
- `isHaarMeasure_harrisIdentityComponentZeroMeasure`: for a Haar measure `μ` it is a Haar
  measure, by `isHaarMeasure_comap_harrisMultiplierOneInclusion` and the invariance of Haar
  measures under topological group isomorphisms (`ContinuousMulEquiv.isHaarMeasure_map`).
