# The algebra `R(𝔤, K)` of `K`-finite distributions supported on `K`

Module `Langlands.Representation.RealReductive.KFiniteDistributionAlgebra`, namespace
`Langlands.RealReductive.RealReductiveGroup`. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with maximal compact subgroup `K = R.maximalCompact`, the module
defines the convolution algebra `R(𝔤, K)` of the `K`-finite distributions on `G` supported on
`K` (the Hecke algebra of the pair `(𝔤, K)`), its action on test functions and on
representations, its convolutions with functions, the bi-`K`-finite test functions, the
transport by automorphisms of `G` preserving `K`, and the twisted cocentre. These are the
objects of the entry S11.0 of the design note `notes/representation/real-reductive-groups-design.md`
(`KFiniteMultiplierStatement`). The module proves only the elementary facts listed below.

## Test functions and the action of distributions

- `smoothTestFunctions : Submodule ℂ (G → ℂ)`: `C_c^∞(G)`, the functions smooth for the
  exponential charts `R.expChartedSpace` (the manifold test functions
  `manifoldTestFunctions` of those charts) with compact support; `mem_smoothTestFunctions`
  unfolds it, and `comp_mem_smoothTestFunctions` shows that composition with a smooth
  homeomorphism of `G` preserves it.
- A compactly supported distribution `a` on `G` is represented by the operator
  `f ↦ (x ↦ a(y ↦ f(x y)))` on `C_c^∞(G)`, an element of `Module.End ℂ R.smoothTestFunctions`.
  This is multiplicative for the convolution of distributions: if `a` acts by `A` and `b` by
  `B`, then `(A B f)(x) = ∫∫ f(x y z) db(z) da(y)`, the action of `a * b`.
- `envelopingTestAction : U(𝔤_ℂ) →ₐ[ℂ] Module.End ℂ R.smoothTestFunctions`: the action of
  the distributions supported at `1`, `(X f)(g) = d/dt f(g exp(tX))|_{t=0}` for `X ∈ 𝔤`. It is
  the Library's action `Langlands.Archimedean.rightRegularTestEnvelopingAction` composed with
  `complexChartLieHom`, the complexification of the identification `R.expChartLieEquiv` of
  `𝔤` with the tangent Lie algebra at `1`.
- `IsKFiniteDensity h`: `h : G → ℂ` is continuous on `K` and its left translates by `K`,
  restricted to `K`, span a finite-dimensional space. The measures `h dk`, `dk` the Haar
  measure `R.maximalCompactHaar` of mass one, are the `K`-finite measures on `K`; a
  continuous `K`-finite function on `K` is a finite sum of matrix coefficients, so these are
  also the `K`-finite distributions on `K` (`R(K)` in Knapp–Vogan 1995, §I.2).
- `kAverage a` (for `a ∈ C(K, ℂ)`) and `densityOperator h`: the operator of the measure
  `h dk`, `f ↦ (x ↦ ∫_K h(k) f(x k) dk)` (`kAverage_apply`, `densityOperator_apply`), and `0`
  when `h` is not continuous on `K`. That the average is again a test function is the
  Library's `Langlands.Archimedean.leftAverageManifoldTest`, applied to `f ∘ inv`.
- `distributionPairing a f`: `⟨a, f⟩ = (a f)(1)` for a test function `f`, `0` otherwise.
- `leftConvolution a ψ` and `rightConvolution ψ a`: the functions
  `(a * ψ)(z) = ⟨a, y ↦ ψ(y⁻¹ z)⟩` and `(ψ * a)(z) = ⟨a, y ↦ ψ(z y⁻¹)⟩`.
- `IsDistributionActionValue π a v w`: `w = π(a) v` for a representation
  `π : G →* (V →L[ℂ] V)`, meaning: for every continuous linear form `ℓ` and every test function
  `f` equal to the matrix coefficient `g ↦ ℓ(π(g) v)` on a neighbourhood of `K`,
  `ℓ(w) = ⟨a, f⟩`. For a smooth vector `v` of a locally convex `V` and `a` supported on `K`,
  `ℓ(π(a) v) = a(g ↦ ℓ(π(g) v))` is the usual definition of `π(a) v`, and the relation
  determines `w`. For `a = u * h dk`, `π(a) v = dπ(u) π(h dk) v`.
- `isDistributionActionValue_densityOperator` (theorem): on a Hilbert space, if
  `HasIntegratedOperator π K dk h T` (`T v = ∫_K h(k) π(k) v dk`) and `h` is continuous on
  `K`, then `IsDistributionActionValue π (densityOperator h) v (T v)` for every `v`. The
  proof moves `ℓ` inside the Bochner integral and uses that `f` equals the matrix
  coefficient on `K`.
- `biKFiniteTestFunctions : Submodule ℂ (G → ℂ)`: the test functions `f` whose translates
  `g ↦ f(k₁ g k₂)`, `k₁, k₂ ∈ K`, lie in a finitely generated submodule.

## Automorphisms preserving `K`

- `SmoothKAutomorphism R`: a group automorphism `σ` of `G` with `σ` and `σ⁻¹` smooth for the
  exponential charts and `σ(K) = K`; `refl`, `trans` (the composite `x ↦ σ(τ(x))`) and
  `toHomeomorph`.
- `SmoothKAutomorphism.pullback σ`: `f ↦ f ∘ σ` on `C_c^∞(G)`, a linear equivalence.
- `SmoothKAutomorphism.transport σ`: `σ_* T = c_{σ⁻¹} ∘ T ∘ c_σ` with `c_σ f = f ∘ σ`, an
  algebra automorphism of `Module.End ℂ R.smoothTestFunctions` (Mathlib's
  `LinearEquiv.conjAlgEquiv`); `transport_apply_apply` gives
  `(σ_* T f)(x) = (T (f ∘ σ))(σ⁻¹ x)` and `transport_trans` gives
  `(σ ∘ τ)_* = σ_* ∘ τ_*`. For the operator of a distribution `a`, `σ_*` gives the operator of
  the push-forward `σ_* a`: `⟨σ_* a, f⟩ = ⟨a, f ∘ σ⟩`.

## The algebra and its twisted cocentre

- `kFiniteDistributionAlgebra : NonUnitalSubalgebra ℂ (Module.End ℂ R.smoothTestFunctions)`:
  the non-unital subalgebra generated by the operators `σ_*(u * h dk)` for
  `u ∈ U(𝔤_ℂ)`, `h` with `IsKFiniteDensity h` and `σ` a `SmoothKAutomorphism`
  (`envelopingTestAction u * densityOperator h`, transported by `σ`).
  `transport_mem_kFiniteDistributionAlgebra` shows that it is stable under every `σ_*`, and
  `SmoothKAutomorphism.distributionTransport σ` is the restriction of `σ_*`, a non-unital
  algebra endomorphism of `R(𝔤, K)`. The instance `NonUnitalRing` of the subalgebra is given
  explicitly.
- `KFiniteDistributionTwistedCocentre σ`: the quotient `Langlands.TwistedCocentre` of
  `R(𝔤, K)` by the additive subgroup generated by the twisted commutators
  `σ_*(a) * b − b * a`. For an involution `σ` it is also the quotient by the subgroup
  generated by the `a * b − b * σ_*(a)` (replace `a` by `σ_*(a)`).

**Why this is `R(𝔤, K)`.** Knapp–Vogan define `R(𝔤, K)`, for `G` unimodular, as the
convolution algebra of the left `K`-finite distributions on `G` with support in `K`
(1995, §I.4, p. 67). By their Corollary 1.71, p. 71, the map `T ⊗ u ↦ T * u` is an
isomorphism `R(K) ⊗_{U(𝔨)} U(𝔤) ≅ R(𝔤, K)`, so `R(𝔤, K)` is spanned by the `T * u` with
`T ∈ R(K)`, and by their Proposition 1.83, p. 74, every element is two-sided `K`-finite.
Inversion `g ↦ g⁻¹` therefore maps `R(𝔤, K)` onto itself, sending `T * u` to `ǔ * Ť`, so
`R(𝔤, K)` is also spanned by the `u * h dk`, the generators with `σ = 1`. Since
`σ_*(u * h dk) = dσ(u) * ((h ∘ σ⁻¹) dk)` and `h ∘ σ⁻¹` is again `K`-finite on `K`, the other
generators lie in the same span, and the span of the `u * h dk` is closed under convolution.
So `kFiniteDistributionAlgebra` is the image of Knapp–Vogan's `R(𝔤, K)` in the operators on
`C_c^∞(G)`; the map is injective because `⟨a, f⟩ = (a f)(1)` recovers `a`. These identifications
are not proved in the module: it generates by the `σ_*`-images so that stability under every
`σ_*` holds by construction.

## Examples

- `G = ℝ^×` (`𝔸 = ℝ`, `†` the identity), `K = {±1}`, `𝔨 = 0`, `𝔭 = 𝔤 = ℝ`. `U(𝔤_ℂ) = ℂ[X]` with
  `(X f)(x) = d/dt f(x e^t)|_{t=0}`, and every function on `K` is `K`-finite, with
  `(densityOperator h f)(x) = (h(1) f(x) + h(−1) f(−x)) / 2`. The operators `X` and
  `f ↦ f(−·)` commute, so `R(𝔤, K) ≅ ℂ[X] ⊗ ℂ[ℤ/2]`, commutative and unital. For
  `θ(x) = x⁻¹` (the involution `s = id` of `ℝ`), `θ_*` fixes `ℂ[ℤ/2]` and sends `X` to `−X`;
  the twisted commutators `θ_*(a) b − b a = (θ_*(a) − a) b` span the ideal generated by `X`,
  and the twisted cocentre is `ℂ[ℤ/2]`, the densities on `K`.
- `G = ℂ^×` (`𝔸 = ℂ` as an `ℝ`-algebra, `†` complex conjugation), `K = U(1)`, `𝔨 = iℝ`,
  `𝔭 = ℝ`. The `K`-finite densities are the trigonometric polynomials `∑ c_n e^{inφ}`; for
  `Y = i ∈ 𝔨`, `Y * (e^{inφ} dk) = −in e^{inφ} dk`, so
  `R(𝔤, K) ≅ ℂ[X_𝔭] ⊗ (⊕_{n ∈ ℤ} ℂ e^{inφ} dk)`, with `X_𝔭 = 1 ∈ 𝔭`. It is commutative and
  has no unit (`R(K) = ⊕_n ℂ e^{inφ} dk` has none), which is why the module uses non-unital
  subalgebras.

## Sources

- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*,
  Princeton Mathematical Series 45, 1995, Chapter I: `R(K)`, §I.2; the definition of
  `R(𝔤, K)` in the group case, §I.4, p. 67; Corollary 1.71, p. 71; Proposition 1.83, p. 74.
- J. Arthur, *A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983),
  §III.4, pp. 85–88, multiplies smooth bi-`K`-finite test functions by multipliers; J.-P.
  Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 4, p. 611, does so for the measures `h dk` with `h` a `K`-finite density on `K`
  and a multiplier coming from a `W`-invariant smooth compactly supported density on the
  Cartan parameter space. The extension to all of `R(𝔤, K)`, distributions with derivatives
  included, is the design note's item S11.0 (`KFiniteMultiplierStatement`).
