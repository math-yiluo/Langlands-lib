# Proof of the injectivity of the product Satake transform of the relative similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivityProof` proves

`SimilitudeChartDatum.productSatakeInjectivity : ProductSatakeInjectivity D`

for every chart datum `D : SimilitudeChartDatum F n`, at the parameters of the statement
`ProductSatakeInjectivity` (module `SimilitudeChartSatakeInjectivity`). Here `F₀` is a
nonarchimedean local field of characteristic zero, `I` is a finite nonempty index type, each
`F i` is a nonarchimedean local field of characteristic zero with an `F₀`-algebra structure,
and `n ≠ 0`. Let `f` be a locally constant, compactly supported complex function on the product
`D.P₀` of the base similitude groups, invariant on both sides under the product level `D.K₀`.
If the Satake transform `D.satakeTransform₀ f χ` vanishes at every unramified character `χ` of
the product torus `D.T₀`, then `f = 0`.

## Source and route

Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I (1979), §4.2,
Theorem 4.1 (stated on printed p. 147, where it is attributed to Satake), says that the Satake
map is an algebra isomorphism from the spherical Hecke algebra onto `ℂ[Λ]^W`. Part (C) of its
proof (printed p. 148) shows that the map is bijective. It expands the Satake transforms of
the characteristic functions of the double cosets in a basis of `ℂ[Λ]^W`. The coefficients
`c(λ, λ')` of (25)–(26) are triangular, and (27) gives `c(λ, λ) ≥ δ(m)^{-1/2} > 0`. The transform
of the statement is Cartier's `ω_χ(f) = ∫_M Sf(m) χ(m) dm` of (28) (printed p. 149), at the
unramified characters `χ` of the product torus.

The Lean proof follows Cartier's two ingredients, the Cartan decomposition with Weyl-sorted
representatives and the triangularity of the double cosets, but it does not pass through a
basis of the Hecke algebra. It argues directly on a nonzero `f`, in two steps.

1. **Characters.** The Satake transform at characters that factor through the Cartan
   cocharacter is a finite linear combination of distinct characters of a dual group, with the
   Satake coefficients as coefficients. By Dedekind's linear independence of characters, if
   the transform vanishes, every Satake coefficient `D.satakeCoefficient₀ f t` vanishes.
2. **Triangularity.** A nonzero `f` has a nonzero Satake coefficient. Take a sorted torus
   point `t₀` with `f(t₀) ≠ 0` that is minimal for the order of suffix sums of the diagonal
   orders. Triangularity shows that on the translated radical `t₀ N₀` the function `f` takes
   only the values `0` and `f(t₀)`. So the radical integral is a positive integer multiple of
   `f(t₀)`. This is the analogue of Cartier's `c(λ, λ) ≠ 0` together with the vanishing of
   `c(λ, λ')` below the diagonal.

The sorted Cartan decomposition and the triangularity bound for one similitude group are
`SimilitudeModel.sorted_cartan` and `SimilitudeModel.suffixSum_le_of_mul_eq` of the module
`SimilitudeSortedCartan`.

## Finiteness

- `finite_classes_ne_zero`: let `P` be a topological group, `K` an open subgroup, `f : P → ℂ`
  with compact support, `ρ : N →* P` a homomorphism and `y ∈ P`. Then only finitely many
  classes of `N ⧸ ρ⁻¹(K)` contain a point `u` with `f(y ρ(u)) ≠ 0`. The support is covered by
  finitely many cosets `x K`, and the points `y ρ(u)` of a single coset `x K` form a single
  class.

## Chart data

- `cartanOrd₀_mul`, `cartanOrdHom₀`, `cartanOrdHom₀_apply`: the Cartan cocharacter
  `D.cartanOrd₀` (diagonal orders of every factor at every index) is additive. As a
  homomorphism it maps `D.T₀` to `Λ = Multiplicative (∀ i, W_i → Fin n → ℤ)`.
- `cartanOrdHom₀_eq_one_of_mem`, `cartanOrd₀_eq_of_mem`: torus points in the level, and hence
  torus points in the same class modulo `U = ι₀⁻¹(K₀)`, have the same Cartan cocharacter. This
  uses `SimilitudeModel.mem_K_iff_diagonalOrd_eq_zero`. Conversely, equal cocharacters give the
  same class (`torusι₀_inv_mul_mem_K₀`), so the cocharacter is injective on `D.T₀ ⧸ U`.
- `apply_mul_mul_of_mem`: `f(k y k') = f(y)` for `f` bi-`K₀`-invariant and `k, k' ∈ K₀`.
- `satakeCoefficient₀_eq_zero_of_satakeTransform₀` (**step 1**): if `f` is bi-`K₀`-invariant
  and `D.satakeTransform₀ f χ = 0` for every unramified character `χ`, then
  `D.satakeCoefficient₀ f t = 0` for every `t`. The coefficient is constant on the classes
  modulo `U` (`satakeCoefficient₀_mul_of_mem_K`), and it vanishes outside the finite set `s` of
  classes given by `finite_satakeCoefficient₀_ne_zero`. For a character `ψ : Λ →* ℂˣ`, the
  composite `χ = ψ ∘ cartanOrdHom₀` is unramified. Since `U` has volume one and countable
  index (`integral_eq_tsum_of_quotient`), the transform at `χ` equals
  `∑_{q ∈ s} C(q) · ψ(L(q))`, where `C(q)` is the coefficient on the class `q` and `L` is the
  injective map induced by the cocharacter. The evaluations `ψ ↦ ψ(l)` at distinct `l ∈ Λ` are
  distinct characters of `Λ →* ℂˣ`: by `exists_character_ne_one`, characters of the
  commutative group `Λ` separate its points. So `linearIndependent_monoidHom` gives `C(q) = 0`
  for `q ∈ s`.
- `comap_radical_K₀_eq_pi`: the radical points of `D.K₀` form the product of the radical levels.
  So they form an open subgroup of `D.N₀` of volume one for the product of the measures
  `radicalHaar` (`SimilitudeModel.radicalHaar_level`).
- `integral_radical_ne_zero`: let `f` be bi-`K₀`-invariant with `f(y) ≠ 0`, and suppose
  `f(y ρ₀(u))` is `f(y)` whenever it is nonzero. Then `∫_{N₀} f(y ρ₀(u)) du` is the number of
  classes of `N₀` modulo the radical level on which the integrand is nonzero, times `f(y)`. This
  number is finite by `finite_classes_ne_zero` and at least one because of the class of `1`. So
  the integral is nonzero.
- `prod_sqrt_borelModulus_ne_zero`: the normalizing factor `∏_i δ_i(t_i)^{1/2}` is nonzero,
  since the moduli are positive.
- `exists_satakeCoefficient₀_ne_zero` (**step 2**): a nonzero bi-`K₀`-invariant test function
  has a nonzero Satake coefficient. Choose `x` with `f(x) ≠ 0` and write it factorwise by the
  sorted Cartan decomposition as `k₁ ι₀(t) k₂`. Then `f(ι₀(t)) = f(x) ≠ 0`, and the diagonal
  orders of `t` decrease at every factor and index. Let `X` be the set of such sorted torus
  points `s` with `f(ι₀(s)) ≠ 0`. Let `sfx(s)` be the vector of suffix sums
  `suffixSum (cartanOrd₀ s i w) j`, for `j ≤ n`, ordered componentwise. The image of `X` under
  `sfx` is finite: `sfx` is constant on classes modulo `U`, and `finite_classes_ne_zero` bounds
  the classes meeting the support. So some `t₀ ∈ X` has a minimal `sfx(t₀)`
  (`Set.Finite.exists_minimalFor'`). Let `u ∈ N₀` with `f(ι₀(t₀) ρ₀(u)) ≠ 0`. Write
  `ι₀(t₀) ρ₀(u) = l₁ ι₀(t₁) l₂` with `t₁` sorted. Then `t₁ ∈ X`, and
  `SimilitudeModel.suffixSum_le_of_mul_eq` in every factor gives `sfx(t₁) ≤ sfx(t₀)`. By
  minimality the two are equal, so the cocharacters agree (`eq_of_forall_suffixSum_eq`), and
  `ι₀(t₁⁻¹ t₀) ∈ K₀`. Hence `f(ι₀(t₀) ρ₀(u)) = f(ι₀(t₁)) = f(ι₀(t₀))`.
  `integral_radical_ne_zero` and `prod_sqrt_borelModulus_ne_zero` then show
  `D.satakeCoefficient₀ f t₀ ≠ 0`.
- `productSatakeInjectivity`: if `f ≠ 0`, step 2 gives a nonzero Satake coefficient, which
  contradicts step 1.

## Dependencies

The module imports `SimilitudeSortedCartan` (sorted Cartan decomposition and triangularity),
`SimilitudeChartNormVanishing` (`exists_character_ne_one`) and the statement module
`SimilitudeChartSatakeInjectivity`. Through these it uses `SimilitudeChartSatakeTwist`
(`finite_satakeCoefficient₀_ne_zero`, `satakeCoefficient₀_mul_of_mem_K`) and
`SimilitudeChartSatakeIntegral` (`integral_eq_tsum_of_quotient`, `torusι₀_inv_mul_mem_K₀`).
