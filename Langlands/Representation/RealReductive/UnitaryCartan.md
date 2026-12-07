# The diagonal compact Cartan subgroup of a product of unitary groups

Module `Langlands.Representation.RealReductive.UnitaryCartan`, namespace
`Langlands.RealReductive`.

For a finite type `ι`, `n : ℕ` and `p : ι → ℕ`, the group
`G = ∏_{i∈ι} U(p_i, n − p_i)` is realized as `productUnitaryGroup ι n p`, the unitary group
of the involution `productUnitaryInvolution ι n p` of `ι → M_n(ℂ)` that acts on each factor
by the signature adjoint `X ↦ J_{p_i} X^* J_{p_i}` (`AlgebraInvolution.pi` of
`signatureAdjoint`, with `J_r = diag(1, …, 1, −1, …, −1)` having `r` entries `1`), so that
`G = {g : g_i J_{p_i} g_i^* J_{p_i} = 1 for every i}`; in each factor this is Wallach,
*Real Reductive Groups I*, Example 2.1.2 (7), p. 43. The module defines the diagonal compact
Cartan subgroup of `G` in angle coordinates, the objects attached to a singular point of it,
the measures, and the stable and signed stable orbital integrals. It states three results on
stable orbital integrals near a singular elliptic point: Shelstad's smooth extension
(Lemma 2.9.2), Harish-Chandra's limit formula for the derivative of a normalized orbital
integral, and Shelstad's limit formula (Lemma 2.9.3). The module states these results and
does not prove them.

No bound on `p` is imposed. If `p_i ≥ n`, then `J_{p_i}` is the identity and the factor `i`
is `U(n)`, exactly as for `p_i = n`; every object of the module (the group, its measures,
`noncompactCollisionCount`, `realStabilizer`) is then the one for `p_i = n`. For `p_i ≤ n`
the factor is `U(p_i, n − p_i)`.

These items are the group part of D13.4 and the items D13.5, S13.5, S13.6 and S13.7 of the
design note `notes/representation/real-reductive-groups-design.md` (WP13). The helper
definitions `ProductMatrices`, `unitaryMatrices`, `TorusAngles`, `circlePoint`,
`angleMatrices`, `angleUnit`, `torusPointHom`, `rootDirection`, `centralizerLie`,
`pointCentralizer`, `definiteSignature` and `HasNonEllipticStableVanishing` name the objects
that the note describes in words; they are introduced below with their meaning.

## The group and its points

- `ProductMatrices ι n = ι → M_n(ℂ)`; `unitaryMatrices g` is the family of matrices of
  `g ∈ G`. The group `G ⊆ (ι → M_n(ℂ))ˣ` carries the subspace topology and its Borel
  σ-algebra (instances `productUnitaryGroup.instMeasurableSpace` and
  `productUnitaryGroup.instBorelSpace`); so do the diagonal torus, the centralizers
  `pointCentralizer δ` and the coset spaces `G_δ \ G` below.
- `IsTestFunction f`: `f` has compact support and is the restriction of a `C^∞` function
  of the matrix entries, as the Library's `Langlands.Shimura.ClozelRealPlace.IsTestFunction`
  for one factor.
- `IsRegularPoint γ`: the characteristic polynomial of every `γ_i` has `n` distinct roots.
- `IsEllipticPoint γ`: every root of the characteristic polynomial of every `γ_i` has
  absolute value one.
- `IsStablyConjugate γ δ`: `γ` and `δ` are conjugate in `(ι → M_n(ℂ))ˣ = ∏_i GL_n(ℂ)`. The
  derived groups `SU(p_i, n − p_i)` are simply connected, so this is stable conjugacy.

## The diagonal torus

- `TorusAngles ι n = ι × Fin n → ℝ`; `circlePoint x = e^{ix}`; `torusPoint θ` is the point with
  `γ_i = diag(e^{iθ(i,1)}, …, e^{iθ(i,n)})` (`angleUnit_mem` shows that it lies in `G`), and
  `torusPointHom` is the homomorphism `θ ↦ torusPoint θ` from the additive group of angles.
  Its range `diagonalTorus` is the diagonal torus `T`, a compact Cartan subgroup of `G`.
  `torusLie` is its Lie algebra, the diagonal matrices with imaginary entries.
- `vandermonde θ = V(θ) = ∏_i ∏_{k<l} (e^{iθ(i,k)} − e^{iθ(i,l)})`. The point
  `torusPoint θ` is regular exactly when `V(θ) ≠ 0`.
- For `z = torusPoint θ₀`: `collisionRoots θ₀` is the set `R_z` of `(i, k, l)` with `k < l`
  and `z_{ik} = z_{il}`, the positive roots of the centralizer `G_z` relative to `T`;
  `rootDirection (i, k, l) = e_{ik} − e_{il}`; and
  `collisionDerivative θ₀ F θ = ∂(ϖ_z)F(θ)` is the `|R_z|`-th derivative of `F` at `θ`
  (Mathlib's `iteratedFDeriv`) applied to the directions of the roots in `R_z`.
- `noncompactCollisionCount θ₀ = q(G_z)`: the number of `(i, k, l) ∈ R_z` with
  `k < p_i ≤ l`. If the eigenvalue `λ` occurs `p_{iλ}` times among the first `p_i` diagonal
  entries of `z_i` and `q_{iλ}` times among the last `n − p_i`, then
  `G_z ≅ ∏_{i,λ} U(p_{iλ}, q_{iλ})` and `q(G_z) = ∑_{i,λ} p_{iλ} q_{iλ}` is half the
  dimension of its symmetric space.
- `complexStabilizer θ₀ = W_ℂ(z)`: the `w ∈ ∏_i S_n` with `z_{i,w_i(k)} = z_{ik}`;
  `realStabilizer θ₀ = W(G_z, T)`: those `w` that also preserve every set `{k : k < p_i}`;
  `weylRatio θ₀ = |W(G_z, T)| / |W_ℂ(z)|`.

## Measures

- `HasTraceDensity ι n μH matrices V c`: for every real basis of the subspace `V` of
  `ι → M_n(ℂ)`, the `μH`-measure of the exponential of the box of side `2ε` in that basis,
  divided by `(2ε)^{dim V}`, tends to `c` times `|det B(b_i, b_j)|^{1/2}`, where
  `B(X, Y) = ∑_i Re tr(X_i Y_i)`. This is the Library's
  `Langlands.Shimura.KottwitzReal.HasTraceDensity` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealTests`), with the real places of a field replaced
  by `ι`. It normalizes the Haar measures of all centralizers in `G`, of the torus and of
  the centralizers in the compact form by one scale `c`. The Haar measure `μG` of `G` is
  arbitrary: each orbital integral is proportional to it, and so are both sides of each
  limit formula below.
- `centralizerLie δ = {X : σ_p(X) = −X, Xδ = δX}` is the Lie algebra of the centralizer
  `pointCentralizer δ` (the Library's `twistedCentralizer` for the identity automorphism).
- `OrbitMeasures μG δ c`: a left- and right-invariant Haar measure on `G_δ` with trace
  density `c` on `centralizerLie δ`, and a measure on `G_δ \ G` compatible with it and `μG`
  (`Langlands.QuotientIntegration.IsCompatible`), as the Library's
  `Langlands.Shimura.ClozelRealPlace.OrbitMeasures` for one factor. The orbital integral
  `O_δ(f) = ∫_{G_δ \ G} f(x⁻¹ δ x) dx` is the Library's
  `Langlands.TraceFormula.orbitalIntegral` for the quotient measure.
- `StableClassMeasures μG γ c`: representatives `δ_1, …, δ_r` of the `G`-conjugacy classes
  in the stable class of `γ` (every `δ_j` is stably conjugate to `γ`, the `δ_j` are pairwise
  not conjugate in `G`, and every element stably conjugate to `γ` is conjugate to one of
  them), with `OrbitMeasures` for each, as the Library's
  `Langlands.Shimura.ClozelRealPlace.UnitaryStableClass` for one factor;
  `stableOrbitalIntegral f = SO_γ(f) = ∑_j O_{δ_j}(f)`.
- `TorusStableClassMeasures μG θ₀ c`: the same data for the stable class of `torusPoint θ₀`
  with torus representatives `torusPoint θ_j`; `signedStableOrbitalIntegral f` is Shelstad's
  `O^{st}_z(f) = ∑_j (−1)^{q(G_{δ_j})} O_{δ_j}(f)`, with `q(G_{δ_j}) =
  noncompactCollisionCount θ_j`; it equals `SO_z(f)` when `z` is regular, where every
  sign is `+1`. Every element stably conjugate to `z` is semisimple with eigenvalues of
  absolute value one, so it is conjugate in `G` into `T`, and torus representatives exist.
  Source: Shelstad 1983, p. 2.19, where `q(δ) = q(G⁰_δ)`; the centralizers here are
  connected.
- `definiteSignature ι n` is the signature `p_i = n`, for which the group is the compact form
  `Ḡ = ∏_i U(n)`. `CompactFormMeasures θ₀ c` consists of Haar measures of trace density `c`
  on `T` and on the centralizer `Ḡ_z` of `z` in `Ḡ` (the compact inner form of `G_z`), and
  `CompactFormMeasures.volume = vol(T \ Ḡ_z) = μ(Ḡ_z) / μ(T)`.

## Statements

All three statements quantify over a Haar measure `μG` on `G`, a density scale `c > 0` and
a test function `f`.

- `HasNonEllipticStableVanishing μG c f`: `SO_γ(f) = 0` for every regular `γ` that is not
  elliptic and every `StableClassMeasures μG γ c`. This is Shelstad's hypothesis (2.9.1),
  the vanishing of the stable orbital integrals on every Cartan subgroup that is not compact
  modulo the centre: the centre of `G` is compact, and a regular point lies in a compact
  Cartan subgroup exactly when it is elliptic.
- `UnitaryStableSmoothExtensionStatement`: for every Haar measure `μG`, `c > 0` and test
  function `f` with this vanishing, there is a `C^∞` function
  `F` of the angles with `F θ = SO_{torusPoint θ}(f)` whenever `V(θ) ≠ 0`, for every choice
  of `StableClassMeasures` at `torusPoint θ`. Source: Shelstad 1983, Lemma 2.9.2 (p. 2.19
  of the manuscript), which states the smooth extension of the stable orbital integral to
  every compact Cartan subgroup. The properties of orbital integrals used there are
  Bouaziz 1994, §3.2, conditions I1–I4, and Théorème 3.2.1 (pp. 579–581), with the stable
  version Théorème 6.2.1 (p. 592).
- `UnitaryOrbitalDerivativeLimitStatement`: for every `θ₀`, `OrbitMeasures` `M_z` at
  `z = torusPoint θ₀` and `CompactFormMeasures` `N`, there is `Φ` with
  `Φ θ = V(θ) O_{torusPoint θ}(f)` at regular `θ` (for every choice of orbit measures),
  `Φ` is `C^∞` on the open set of regular angles, `∂(ϖ_z)V(θ₀) ≠ 0`, and as `θ → θ₀`
  through regular angles (the filter `𝓝[{θ | V(θ) ≠ 0}] θ₀`)
  `∂(ϖ_z)Φ(θ) → (−1)^{q(G_z)} · weylRatio θ₀ · ∂(ϖ_z)V(θ₀) · vol(T \ Ḡ_z) · O_z(f)`.
  The limit is the same from every chamber, although `Φ` itself jumps across the walls of
  noncompact roots. No vanishing hypothesis is assumed. The normalization by `V` agrees with
  Harish-Chandra's `Δ = ξ_ρ ∏_{α>0} (1 − ξ_α^{-1})`: in the factor `i`,
  `∏_{k<l} (e^{iθ(i,k)} − e^{iθ(i,l)}) = e^{i(n−1)/2 · ∑_k θ(i,k)} ∏_{k<l} 2i sin((θ(i,k) − θ(i,l))/2)`,
  where the product of sines is the factor `i` of `Δ` on `T` for the positive roots
  `e_{ik} − e_{il}`, `k < l`, and the exponential is constant along every root direction,
  so it passes through `∂(ϖ_z)`. Source: Harish-Chandra, *Discrete series for
  semisimple Lie groups II*, Acta Math. 116 (1966), Lemma 23, p. 33, for connected
  semisimple groups, with `G = Z · ∏_i SU(p_i, n − p_i)` for a compact central torus `Z`.
  Shelstad 1983, p. 2.21, gives the constant in her normalization. The constant above is
  the one for `V`, angle derivatives and one trace-form density. Three checks, given in
  the design note (item S13.6), fix it: the compact case `p_i = n`, where it is `+1` with
  ratio `1`; summation over a stable class, which gives Shelstad's Lemma 2.9.3; and the
  comparison of `su(1,1)` with `su(2)`. The ratio `weylRatio θ₀` is
  `∏_{i,λ} binom(m_{iλ}, p_{iλ})⁻¹`, with `m_{iλ} = p_{iλ} + q_{iλ}` the multiplicity of `λ`
  in `z_i`.
- `UnitaryStableOrbitalLimitStatement`: under the vanishing hypothesis, for every `θ₀`,
  `TorusStableClassMeasures` `M_z` and `CompactFormMeasures` `N`,
  `SO_{torusPoint θ}(f) → vol(T \ Ḡ_z) · O^{st}_z(f)` as `θ → θ₀` through regular angles,
  uniformly in the choice of `StableClassMeasures` at `torusPoint θ`: for every `ε > 0`
  there is `δ > 0` such that `‖SO_{torusPoint θ}(f) − vol(T \ Ḡ_z) · O^{st}_z(f)‖ < ε` for
  every regular `θ` at distance less than `δ` from `θ₀` and every such choice. Equivalently,
  `F θ₀ = vol(T \ Ḡ_z) · O^{st}_z(f)` for the function `F` of the smooth extension.
  Source: Shelstad 1983, Lemma 2.9.3 (p. 2.20 of the manuscript), with `O^{st}` as defined
  on p. 2.19.

## Sources

- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real
  groups*, Publ. Math. Univ. Paris VII 15 (1983), §2.9: (2.9.1), p. 2.18; Lemma 2.9.2 and
  the definition of `O^{st}`, p. 2.19; Lemma 2.9.3, p. 2.20; the constant, p. 2.21.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  Lemma 23, p. 33.
- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École
  Norm. Sup. (4) 27 (1994), 573–609: §3.2, pp. 579–581; §6, Théorème 6.2.1, p. 592.
