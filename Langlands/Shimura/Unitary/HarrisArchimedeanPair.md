# The pair `(𝔤, K_∞)` of the archimedean Harris similitude group

Module `Langlands.Shimura.Unitary.HarrisArchimedeanPair`.

This module gives the pair data `Langlands.Archimedean.HarishChandraPair` of the real
similitude group of a unitary group of Harris's signature: signature `(n - 1, 1)` at one real
place and `(n, 0)` at the others. The group is the Library's matrix model,
the similitude group of `harrisArchimedeanInvolution n I d`. `realSimilitudesEquiv` identifies
the real points of the similitude group of a Harris CM datum with this model. The module also
defines essential unitarizability of a `(𝔤, K_∞)`-module and the condition that a
representation of `𝔤` is the differential of a representation of `G(ℝ)`. Matsushima's formula
for the cohomology of the Shimura variety uses these notions (Kottwitz 1992, §1, printed
pp. 654–655).

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1 (literature id
  `kottwitz-1992-lambda-adic-simple-shimura`; PDF page = printed page − 652): printed p. 654,
  `X_∞ = G(ℝ)/K_∞` with `K_∞` the centralizer of `h` in `G(ℝ)`; printed p. 655, Matsushima's
  formula in terms of `H^i(𝔤, K_∞; π_∞ ⊗ ξ)`.
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151, 2001, §III.1 (literature id
  `harris-taylor-2001-geometry-cohomology-simple-shimura`): the similitude group `G` and the
  Shimura varieties of this setting. The matrix model and `h` are those of the Library's
  `Langlands.Shimura.Unitary.Domain`.
- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, 1995,
  (0.5), printed p. 6 (literature id `knapp-vogan-1995-cohomological-induction`): infinitesimal
  unitarity.

## The model

Fix `n`, a finite index type `I` (in applications the real embeddings of the totally real
field) with decidable equality, and a distinguished index `d`. Let
`σ = harrisArchimedeanInvolution n I d` be the involution of `A = ∏_{i ∈ I} M_n(ℂ)` given by
`σ(X)_i = J_i X_i^* J_i`, where `J_d = signatureMatrix n (n - 1) = diag(1, …, 1, -1)` and
`J_i = 1` for `i ≠ d`. The group

`HarrisRealGroup n I d = σ.similitudes`

consists of the pairs `(u, ν)` of a unit `u` of `A` and a unit `ν` of `ℝ` with `u σ(u) = ν`.
Its multiplier is `ν`.

### The complexified Lie algebra `HarrisLieAlgebra n I`

`HarrisLieAlgebra n I` is the type `ℂ × ∏_{i ∈ I} M_n(ℂ)`, wrapped in a definition so that it
carries only the instances given here. These are the product ring and `ℂ`-algebra structure,
and the Lie algebra structure of the commutator (`LieRing.ofAssociativeRing`,
`LieAlgebra.ofAssociativeAlgebra`). The bracket is `[(c, X), (c', X')] = (0, X X' - X' X)`.
`mk c X`, `factor` and `matrices` build and read the two coordinates.

Differentiating `u σ(u) = ν` at the identity shows that the Lie algebra of `G(ℝ)` is
`𝔤₀ = {(c, X) ∈ ℝ × A | X + σ(X) = c · 1}`. Writing `X = Y + (c/2) · 1` with `σ(Y) = -Y`
gives `𝔤₀ ≅ ℝ ⊕ ∏_i 𝔲(J_i)`, of real dimension `1 + |I| n²`. The `ℂ`-linear map
`𝔤₀ ⊗_ℝ ℂ → ℂ × A`, `(c, X) ⊗ z ↦ (z c, z X)` is injective: if `(c, X) + i (c', X')` maps to
`0`, then `c = c' = 0` because they are real, so `σ(X) = -X` and `σ(X') = -X'`. Then
`X = -i X'`, and since `σ` is conjugate-linear, `σ(X) = i σ(X') = -i X' = X`, so `X = 0`.
Both sides have complex dimension `1 + |I| n²`, so the map is an isomorphism of complex Lie
algebras. This is why `ℂ × A` is the complexified Lie algebra `𝔤`.

### Definitions

- `harrisLieUnit : HarrisRealGroup n I d →* (HarrisLieAlgebra n I)ˣ`, `(u, ν) ↦ (1, u)`.
- `harrisAd : Representation ℂ (HarrisRealGroup n I d) (HarrisLieAlgebra n I)`, the adjoint
  action `Ad(u, ν)(c, X) = (c, u X u⁻¹)`, which is conjugation by `harrisLieUnit`.
  `harrisAd_apply` and `matrices_harrisAd` compute it, and `harrisAd_lie` shows that each
  `Ad(g)` preserves the bracket.
- `harrisKInfinity : Subgroup (HarrisRealGroup n I d)`, the stabilizer of the Harris
  homomorphism `h = harrisDomainHom n I d` under conjugation. By the Library's
  `ConjugationHom.stabilizer_eq_centralizer` this is the centralizer of the image of `h`, the
  group `K_∞` of Kottwitz (p. 654). It contains the real points `Z(G)(ℝ)` of the centre of
  `G`, in particular the scalars `(r · 1, r²)` for `r ∈ ℝ^×`. The multiplier `r²` is unbounded
  on these scalars, so `K_∞` is not compact. `G(ℝ)/K_∞` is the Library's
  `StandardArchimedeanDomain n I d`.
- `harrisDomainHom_I_distinguished`: at the distinguished index, `h(i) = -i J_d`. The Library's
  `correctedComplexHom n r z` is `diag(z̄, …, z̄, z, …, z)` with `r` entries `z̄`, and
  `r = n - 1` at `d`.
- `harrisKInfinity_commute`: for `k ∈ K_∞`, the matrix `k_d` commutes with `J_d`. This follows
  from the case `z = i`.
- `harrisKAlgebra : LieSubalgebra ℂ (HarrisLieAlgebra n I)`, the subalgebra
  `𝔨 = {(c, X) | X_d J_d = J_d X_d}`. This is the complexified Lie algebra of `K_∞`. At an index
  `i ≠ d`, `h(z)_i = z̄ · 1` is a scalar matrix, so it imposes no condition. At `d`,
  `h(z)_d = z̄ P + z (1 - P)` with `P = (1 + J_d)/2`, so commuting with every `h(z)_d` is
  commuting with `J_d`. The condition is stable under the complex conjugation of `𝔤` with
  respect to `𝔤₀`, `(c, X) ↦ (c̄, c̄ · 1 - σ(X))`, so it cuts out the complexification of
  `Lie(K_∞) = {(c, X) ∈ 𝔤₀ | X_d J_d = J_d X_d}`.
- `harrisAd_mem_kAlgebra`: `Ad(k)` preserves `𝔨` for `k ∈ K_∞`.
- `IsHarrisTangent γ x` for a curve `γ : ℝ → G(ℝ)` and `x = (c, X)`: `γ(0) = 1`, the function
  `t ↦ ν(γ(t))` (as a complex number) has derivative `c` at `0`, and every entry
  `t ↦ γ(t)_{i,a,b}` of the matrix part has derivative `X_{i,a,b}` at `0`.
- `harrisRealForm`: the real form
  `𝔤₀ = {(c, X) | Im c = 0 ∧ X + σ(X) = (Re c) · 1}` as a subset of `𝔤`.
- `harrisPair : HarishChandraPair (harrisKInfinity n I d) (HarrisLieAlgebra n I)` with
  `kAlgebra = 𝔨`, `realForm = 𝔤₀`, `ad = harrisAd` restricted to `K_∞`, and `IsTangent` given by
  `IsHarrisTangent` on curves in `K_∞` viewed in `G(ℝ)`.

### The pair data and the Lie group `K_∞`

`HarishChandraPair` is the data of a pair for an abstract group, and
`HarishChandraPair.IsCompatible` lists the conditions that such data satisfy when they come
from a Lie group. The data of `harrisPair` are those of the closed subgroup `K_∞` of the
matrix Lie group `G(ℝ)`, for `I` finite:

- `𝔤₀` is the Lie algebra of `G(ℝ)` and a real form of `𝔤` (see above), and `Ad(g)` preserves it,
  since `σ(u X u⁻¹) = σ(u)⁻¹ σ(X) σ(u)` and `σ(u) = ν u⁻¹`.
- A curve `γ` in `K_∞` with `IsHarrisTangent γ (c, X)` has `c` real, as the derivative of the
  real function `ν ∘ γ`. Differentiating `γ σ(γ) = ν(γ)` and `γ_d J_d = J_d γ_d` at `0` gives
  `X + σ(X) = c · 1` and `X_d J_d = J_d X_d`: the tangent vector lies in `𝔨 ∩ 𝔤₀`.
- Every `(c, X) ∈ 𝔨 ∩ 𝔤₀` is a tangent vector, of the curve `t ↦ (exp(tX), exp(tc))`: here
  `σ(exp(tX)) = exp(t σ(X)) = exp(tc) exp(-tX)` because `σ(X) = c · 1 - X` commutes with `X`,
  and `exp(tX)` commutes with every `h(z)` because `X` does. The space `𝔨` is stable under the
  complex conjugation of `𝔤` with respect to `𝔤₀`, so `𝔨 ∩ 𝔤₀` spans `𝔨` over `ℂ`.
- For a tangent curve `γ` with vector `(c, X)` and `k ∈ K_∞`, the entries of `k γ(t) k⁻¹` have
  derivative `k X k⁻¹` and `ν(k γ(t) k⁻¹) = ν(γ(t))`; and the entries of `γ(t) Y γ(t)⁻¹`, with
  `γ(t)⁻¹ = ν(γ(t))⁻¹ σ(γ(t))`, have derivative `X Y - Y X` at `0`. For `I` finite, every
  linear functional on `𝔤` is a combination of the coordinates.

This module does not contain a Lean proof of `(harrisPair n I d).IsCompatible`; the conditions
on modules below are stated directly with `IsHarrisTangent`, `harrisRealForm` and the
multiplier.

### Conditions on modules

- `IsHarrisEssentiallyUnitarizable ρ π` for a representation `ρ` of `K_∞` and a Lie algebra
  representation `π` of `𝔤` on `V`: there are a real number `t` and a positive definite
  Hermitian form `⟨·, ·⟩` on `V` (`InnerProductSpace.Core ℂ V`) with
  `⟨ρ(k) v, ρ(k) w⟩ = |ν(k)|^t ⟨v, w⟩` for `k ∈ K_∞`, and
  `⟨π(x) v, w⟩ + ⟨v, π(x) w⟩ = t c ⟨v, w⟩` for `x = (c, X) ∈ 𝔤₀`.
  This says that the twist of `(ρ, π)` by the character `|ν|^{-t/2}` of `G(ℝ)` is
  infinitesimally unitary in the sense of Knapp–Vogan (0.5). The twist multiplies `ρ(k)` by
  `|ν(k)|^{-t/2}` and replaces `π(x)` by `π(x) - (t/2) c`. For real `c` the two conditions
  above are exactly invariance and skewness of the form for the twisted module. So the
  `(𝔤, K_∞)`-module of a representation `π_∞` of `G(ℝ)` such that `π_∞ ⊗ |ν|^{-t/2}` is unitary
  has this property. The archimedean components of the automorphic representations in
  Matsushima's formula are of this kind: they are unitary up to a twist by a power of `|ν|`.
- `IsHarrisDifferential τ σ` for a representation `τ` of `G(ℝ)` and a representation `σ` of `𝔤`
  on `W`: for every curve `γ` with `IsHarrisTangent γ x`, every `w` and every linear functional
  `ℓ`, the function `t ↦ ℓ(τ(γ(t)) w)` has derivative `ℓ(σ(x) w)` at `0`. For a
  finite-dimensional algebraic representation (the complexified coefficient system), `σ` is
  the complexified differential of `τ`.
- `harrisTensorCohomology ρ π τ σ q`: `HarishChandraPair.tensorCohomology` of `harrisPair` for
  `(ρ, π)` on `V` and, on `W`, the restriction of `τ` to `K_∞` with the representation `σ` of
  `𝔤`. The definition takes any `ρ, π, τ, σ`. It is the relative cohomology
  `H^q(𝔤, K_∞; V ⊗ W)` when `(ρ, π)` and `(τ|_{K_∞}, σ)` are `(𝔤, K_∞)`-modules
  (`HarishChandraPair.IsGKModule`): then `ρ(k) ⊗ τ(k)` and `π(x) ⊗ 1 + 1 ⊗ σ(x)` satisfy
  `k x k⁻¹ = Ad(k) x`, and the Chevalley–Eilenberg differential preserves the `K_∞`-equivariant
  cochains (`HarishChandraPair.differential_apply_ad`). Without this compatibility of `τ` and
  `σ` the differential of a `K_∞`-equivariant cochain need not be `K_∞`-equivariant. In
  Matsushima's formula `W` is the complexification of a finite-dimensional algebraic
  representation of `G`, `τ` is the action of `G(ℝ)` and `σ` is the complexified differential
  of `τ` (`IsHarrisDifferential τ σ`); then `(τ|_{K_∞}, σ)` is a `(𝔤, K_∞)`-module, with
  `τ(k) σ(x) τ(k)⁻¹ = σ(Ad(k) x)` obtained by differentiating `τ(k γ(t) k⁻¹)`.

## Notes

- `HarrisLieAlgebra n I` is a definition, not a reducible abbreviation for the product, so the
  instances Lean finds on it are the ones listed above. Its bracket, the commutator of the
  product ring, is computed componentwise.
- The module imports Mathlib's real powers, product and matrix topologies, the Library's
  `HarishChandraPair` and `Langlands.Shimura.Unitary.Domain`.
