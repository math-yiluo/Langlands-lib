# Integrability over the split centre of the inversion integrands of smooth functions

In the case `M = G` of the proof of Proposition VII.2.1 of Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
DOI 10.1017/S1474748003000082 (printed pp. 317–318), the Fourier inversion
formula on `A_G` is applied to the function `a ↦ ∫_O (E^G_G ψ_ω)(g) χ_ω(a) dω`.
The source records the continuity of `ω ↦ (E^G_G ψ_ω)(g)` and does not spell
out the integrability over `A_G` that the inversion formula also uses.
Registered source: `waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

This module proves that integrability for functions that are smooth in the
finite-torus coordinates of `Im X(G)`. The argument is internal to the
Library: the inversion integrand at `a` is a Fourier coefficient of the
function on the finite torus, indexed by the valuation coordinates of `a`,
and the Fourier coefficients of a smooth function on a finite torus are
absolutely summable (`summable_norm_torusFourierCoeff` in
`Langlands.HarmonicAnalysis.TorusFourierInversion`).

## Integrability from summable coset values

`integrable_of_summable_norm_cosetValues` is a statement about an arbitrary
topological group `Z` with a measurable multiplication, an open subgroup `Z₀`
with countable quotient `Z ⧸ Z₀`, and a left invariant measure `ρ` with
`ρ(Z₀) < ∞`. If `F : Z → E` is almost everywhere strongly measurable, its norm
is right `Z₀`-invariant, and the values `‖F(q̇)‖` at the coset
representatives `q̇ = Quotient.out q` (`cosetValues` of
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralFourierInversion`)
are summable over `q ∈ Z ⧸ Z₀`, then `F` is integrable for `ρ`.

The proof covers `Z` by the cosets, which are measurable because `Z ⧸ Z₀` is
discrete. Each coset is a left translate of `Z₀` and therefore has measure
`ρ(Z₀)`, and `‖F‖` is constant on it. So `F` is integrable on each coset and
the integrals of `‖F‖` over the cosets are `ρ(Z₀) ‖F(q̇)‖`.
Mathlib's `integrableOn_iUnion_of_summable_integral_norm` concludes.

## The split-centre integrand

Let `G` be a connected reductive group over a nonarchimedean local field `F`
(affine and locally of finite type, with `G(F)` carrying
`rationalPointTopology F G.X`), `T` an affine commutative group scheme over
`F` and `s : T → G` a central morphism such that the image of `T(F)` has
finite index in the valuation image lattice of `G`
(`hindex : (RenardCartan.splitValuationImage s).FiniteIndex`). These are the
premises of `RationalSplitCenterFourierInversion`; `A_G` is the image
`s(T(F))` in `G(F)`. For continuous unitary
characters `c`, `η` of `A_G` and a function `f` on the unitary unramified
characters `Im X(G)`, `rationalSplitCenterInversionIntegrand s hs hindex c η f`
is

`a ↦ η(a⁻¹) ∫_{Im X(G)} f(χ) χ(a) c(a) dχ`,

with the measure `rationalUnitaryUnramifiedCharacterHaar`.

`integrable_rationalSplitCenterInversionIntegrand` proves: if `f`, pulled back
through the inverse of the canonical coordinates
`rationalCanonicalUnitaryUnramifiedCharacterCoordinates G hG`, is a smooth
function on the finite torus (`IsSmoothFiniteTorusFunction`), and `ν` is a
left invariant measure on `A_G` with `ν(A_G ∩ G¹) < ∞`, where
`G¹ = rationalCommonNormKernel G`, then this integrand is integrable for `ν`.

The proof proceeds as follows.

- With `n = rationalValuationCoordinates G hG`, the character `χ` at `g` is the
  torus character of index `n(g)` evaluated at the coordinates of `χ`
  (`rationalUnitaryUnramifiedCharacter_apply`). Transporting the measure to
  the torus by the coordinates turns `∫ f(χ) χ(a) dχ` into the Fourier
  coefficient `torusFourierCoeff μ F_z (n(a))` of the pulled-back function
  `F_z`, for the image measure `μ`, which is a finite Haar measure. Hence the
  integrand at `a` is `η(a⁻¹) · F̂_z(n(a)) · c(a)`, and its norm is
  `‖F̂_z(n(a))‖`.
- The map `a ↦ n(a)` is a homomorphism from `A_G` to `ℤ^r`. Its kernel is
  `A_G ∩ G¹` (`rationalValuationCoordinates_eq_zero_iff`), which is open
  because `G¹` is open (`isOpen_rationalCommonNormKernel`). So the quotient
  of `A_G` by this kernel embeds in `ℤ^r` and is countable, and
  `a ↦ F̂_z(n(a))` factors through the discrete quotient. It is therefore
  continuous, and the integrand, a product of continuous functions, is
  measurable.
- Distinct cosets have distinct coordinates `n(q̇)`, so the coset values are a
  subfamily of the absolutely summable family of Fourier coefficients of
  `F_z` and are summable. The coset lemma above concludes.

## The orbit integrand

For a discrete-series class `ω₀` of `G` modulo `A_G`, the orbit
`O = discreteSeriesOrbit ... ω₀` under `Im X(G)`, a family `cc` of unitary
characters of `A_G` indexed by `O`, a character `η` and a function `Φ` on `O`,
`rationalOrbitInversionIntegrand s hs mu hindex ω₀ cc η Φ` is the integrand
`a ↦ η(a⁻¹) ∫_O Φ(ω) cc(ω)(a) dω` of `RationalOrbitFourierInversion`, for the
normalized orbit measure.

`integrable_rationalOrbitInversionIntegrand` proves that it is integrable for
every left invariant `ν` on `A_G` with `ν(A_G ∩ G¹) < ∞`, under the following
assumptions:

- the twist law `cc(χ ω₀)(a) = χ(a) c(a)` for a continuous unitary character
  `c` of `A_G`;
- `η` is continuous;
- `Φ` is continuous on `O`;
- `z ↦ Φ(χ_z ω₀)` is smooth, where `χ_z` is the character with canonical
  torus coordinates `z`.

`rationalOrbitInversionIntegrand_eq` writes this integrand as `|S|⁻¹` times
the split-centre integrand of `f = Φ ∘ (χ ↦ χ ω₀)`, where `S` is the finite
stabilizer of `ω₀`. So the split-centre theorem applies to `f`.
