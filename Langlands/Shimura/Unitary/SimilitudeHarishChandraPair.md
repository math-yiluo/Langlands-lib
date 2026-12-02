# The pair `(𝔤, K_∞)` of the Harris similitude group

The module `Langlands.Shimura.Unitary.SimilitudeHarishChandraPair` assembles the Lie algebra,
the group `K_∞` and the exponential map of the Harris similitude group `GG` into pair data
`D.archimedeanPair C : HarishChandraPair K_∞ 𝔤_ℂ`, the input of the generic definitions of
`(𝔤, K)`-modules and of their relative cohomology in the module
`Langlands.Representation.Archimedean.HarishChandraPair`.

## Setting

The variables are those of `CentralSimpleUnitaryData` (module
`Langlands.Shimura.Unitary.CMData`): `D : CentralSimpleUnitaryData E K A n`, a central simple
algebra `A` over the CM field `K` with an involution of the second kind, and Harris's charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`. `GG` is the similitude group of
`σ = D.rationalInvolution`, so `GG(S) = σ.Points S = {x ∈ (S ⊗_ℚ A)^× : x x* ∈ S^×}` (Kottwitz
1992, §1, printed p. 654). From the module `Langlands.Shimura.Unitary.SimilitudeArchimedean`:

- `𝔤 = D.realLieAlgebra = {X ∈ ℝ ⊗_ℚ A : X + X* ∈ ℝ · 1}`, the Lie algebra of `GG(ℝ)`, with
  the adjoint action `D.realAdjoint` of `GG(ℝ)`, and `𝔤_ℂ = D.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`;
- `K_∞ = D.archimedeanCentralizer C`, the centralizer in `GG(ℝ)` of `h₀(ℂ)` for Kottwitz's
  `h₀ = D.realPositiveKottwitzHom C`; it contains the real scalars `ℝ^×`, so it is not compact;
- `𝔨 = D.archimedeanCentralizerLie C`, the elements of `𝔤` commuting with `h₀(ℂ)`, and
  `𝔨_ℂ = D.complexArchimedeanCentralizerLie C`, the complex Lie subalgebra of `𝔤_ℂ` generated
  by `1 ⊗ 𝔨`;
- the exponential map `D.pointsExp C : 𝔤 → GG(ℝ)`, `X ↦ (exp X, e^c)` with `X + X* = c`, which
  sends `𝔨` into `K_∞` (`pointsExp_mem_archimedeanCentralizer`), and the derivative of
  `t ↦ exp(tX)` at `0` (`hasDerivAt_realExp_smul`).

From `Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions`: `D.complexAdjoint k = Ad(k) ⊗ 1`,
the adjoint action of `k ∈ GG(ℝ)` on `𝔤_ℂ` by Lie algebra automorphisms.

## Definitions and results

- `complexAdjoint_one`, `complexAdjoint_mul`: `Ad(1) ⊗ 1 = id` and
  `Ad(k k') ⊗ 1 = (Ad(k) ⊗ 1)(Ad(k') ⊗ 1)`.
- `D.archimedeanAdjoint C : Representation ℂ K_∞ 𝔤_ℂ` is `k ↦ Ad(k) ⊗ 1`
  (`archimedeanAdjoint_apply`).
- `realAdjoint_mem_archimedeanCentralizerLie`: for `k ∈ K_∞` and `X ∈ 𝔨`, `Ad(k) X = k X k⁻¹`
  lies in `𝔨`, because `k` and `k⁻¹` commute with `h₀(ℂ)`.
  `complexAdjoint_mem_complexArchimedeanCentralizerLie` deduces that `Ad(k) ⊗ 1` preserves `𝔨_ℂ`:
  it is a Lie algebra automorphism, so it suffices to check the generators `1 ⊗ X`, `X ∈ 𝔨`.
- `D.archimedeanTangent C γ x`, the tangent relation: `γ : ℝ → K_∞` satisfies `γ(0) = 1`, and
  there is `X ∈ 𝔤` with `x = 1 ⊗ X` such that for every real linear functional `ℓ` on
  `ℝ ⊗_ℚ A`, the function `t ↦ ℓ(γ(t))` (with `γ(t)` read through its algebra coordinate
  `Points.realElement`) has derivative `ℓ(X)` at `0`. The algebra coordinate determines a point
  of `GG(ℝ)`, since its multiplier `c` satisfies `c · 1 = x x*` and `ℝ → ℝ ⊗_ℚ A` is injective
  (`injective_algebraMap_real`). `A` is finite-dimensional over `ℚ` (`D.finite_rat`), so
  `ℝ ⊗_ℚ A` is a finite-dimensional real vector space and testing against all functionals is
  differentiability of `γ` at `0` with derivative `X`. The relation is therefore the genuine
  tangent relation of the subgroup `K_∞` of the real Lie group `GG(ℝ)` (a closed subgroup of the
  units of `ℝ ⊗_ℚ A`), restricted to curves through `1`; its tangent vectors are, in addition,
  required to lie in `1 ⊗ 𝔤`.
- `pointsExp_zero`: `exp(0) = 1` in `GG(ℝ)`. `smul_mem_archimedeanCentralizerLie`: `𝔨` is stable
  under real scalars.
- `D.archimedeanOneParameter C hX : ℝ → K_∞`, for `X ∈ 𝔨`, is `t ↦ exp(tX)`, and
  `archimedeanTangent_archimedeanOneParameter` shows that it has tangent vector `1 ⊗ X`. So every
  generator `1 ⊗ X` of `𝔨_ℂ` is a tangent vector.
- `D.archimedeanPair C : HarishChandraPair K_∞ 𝔤_ℂ` has fields
  - `kAlgebra = 𝔨_ℂ`;
  - `realForm = {1 ⊗ X : X ∈ 𝔤}`, the real Lie algebra `𝔤` inside its complexification;
  - `ad = archimedeanAdjoint`, with `ad_lie` from the Lie algebra automorphism `Ad(k) ⊗ 1` and
    `ad_mem_kAlgebra` from `complexAdjoint_mem_complexArchimedeanCentralizerLie`;
  - `IsTangent = archimedeanTangent`.

## Topology

The `(𝔤, K)`-module condition `HarishChandraPair.IsGKModule` asks for continuity of matrix
coefficients on `K_∞`. The topology used is the subspace topology of the Library's topology on
`σ.Points ℝ` (module `Langlands.Shimura.Unitary.Adelic`): `σ.Points ℝ` is a subgroup of
`(ℝ ⊗_ℚ A)^× × ℝ^×`, and the units carry the topology induced from the module topology of
`ℝ ⊗_ℚ A`, the topology of a finite-dimensional real vector space, and from `ℝ`. No new topology
is introduced here.

## Relation to the literature

Kottwitz (1992, printed p. 655) states Matsushima's formula with the relative cohomology
`H^i(𝔤, K_∞; π_∞ ⊗ ξ)` for `𝔤 = Lie(G(ℝ))` and `K_∞` the centralizer of `h`; the data here are
these, complexified as in the pairs `(𝔤, K)` of Knapp–Vogan (1995, (1.64), printed p. 67). Two
differences with Knapp–Vogan's setting: `K_∞` is not compact, since it contains the central
subgroup `ℝ^×` of real scalars, the real points of the split scalar torus `𝔾_m ⊂ GG` (the real
points of the whole centre are larger and also have compact directions, such as an element whose
chart is `i · 1` at one real place and `1` at the others), and `𝔨_ℂ` is generated by `1 ⊗ 𝔨`
instead of being formed as a base change
(Mathlib has no base change of Lie subalgebras); `1 ⊗ 𝔨` spans `𝔨_ℂ` as a complex vector space, as
the bracket of two generators is again a generator (this equality is not formalized).

## Scope

The module does not prove the properties of `HarishChandraPair.IsCompatible` for
`D.archimedeanPair C` (for example that every tangent vector lies in `𝔨_ℂ`, or that the
differential of `Ad` along a tangent curve is the bracket). It proves that the pair data are
well formed and that every element of `1 ⊗ 𝔨` is a tangent vector.
