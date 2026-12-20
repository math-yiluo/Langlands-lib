# Transporters over an extension with a defect from a smaller Henselian ring

Lean module: `Langlands.Endoscopy.Weighted.GeometricFixedCosetLocal`.

## Declarations

- `iterate_modelHom_eq_self`: if `α^m = 1` and `f : M.Hom M α.asIso.hom` has
  `IsIso f.hom`, then the `m`-th iterate of `f.hom` is the identity on the
  points of `M.group` with values in every algebra. The automorphism of
  `M.group` given by `f.hom` has order dividing `m`, because model
  homomorphisms are determined by their generic fibres.
- `henselianFixedCoset : HenselianFixedCosetStatement`, the composite of the
  Library proofs `henselianFixedCosetReduction`, `Dynamic.integralLimit`,
  `henselianFixedCosetRegularCocharacterReduction fixedTorusCentralizer`,
  `henselianFixedCosetTorus` and `henselianFixedCosetUnipotent`.
- `exists_eq_mul_of_defect`, described below.

## `exists_eq_mul_of_defect`

Let `R₀` be a Noetherian domain with fraction field `K₀` of characteristic
zero, `G` a connected reductive group over `K₀` with reductive model `M` over
`R₀`, `α` an automorphism of `G` with `α^m = 1` for a positive `m` invertible in
`R₀` extending to an automorphism `f` of `M`, `i : D ⟶ G` a neutral
representative of its fixed group, and `N` a reductive model of `D` with a
closed subgroup map `e : N.Hom M i`. Let `R` be a Noetherian Henselian local
`R₀`-algebra, and `R'` a Noetherian strictly Henselian valuation domain which is
an `R`-algebra, with `R → R'` injective and `R → κ(R')` surjective, and with
fraction field `K'` a `K₀`-algebra; all algebra structures form commuting
towers. Write `j` for the map `D(K') → G(K')` and `φ` for the multiplicative
comparison `M.genericPointMulEquiv K'` of `G(K')` with `M.group(K')`.

If `x ∈ G(K')` satisfies `φ(x⁻¹ α(x)) = c` for the image `c` in `M.group(K')` of
a point `c₀` of `M.group` with values in `R`, then

$$x = j(d)\,\varphi^{-1}(k)$$

for some `d ∈ D(K')` and `k` the image of a point `k₀` of `M.group` with values
in `R`.

## Proof

1. All data are extended to `R'` and `K'`: `M.baseChange R' K'`,
   `N.baseChange R' K'`, the model maps `baseChangeCoefficients`, the base
   change of `α` and `IsConnectedFixed.baseChange`. The defect of `x` lies in
   the integral points of the extended model
   (`mem_baseChange_coefficientIntegralPoints_iff`), and `henselianFixedCoset`
   over `R'` gives `x = j(d₁) k₁` with `k₁` the image of a point `κ₁` of
   `M.group` with values in `R'`.
2. Since `α ∘ i = i` (`IsConnectedFixed.comp_eq`), `k₁⁻¹ α(k₁) = x⁻¹ α(x)`.
   Transporting through `φ` (`genericPointMulEquiv_naturality` for `f`) and
   using injectivity of `R' → K'` gives `f(κ₁) = κ₁ c₀` in `M.group(R')`.
3. `TwistedFixed.exists_twisted_fixed_lift`, with the Henselian ring `R`, the
   points `c₀` and `κ₁` and the residue map of `R'`, gives a point `k₀` with
   values in `R` with `f(k₀) = k₀ c₀` and the same residue point as `κ₁`.
4. The quotient `y = κ₁ k₀⁻¹` is fixed by `f` and has residue point the
   identity, so by `exists_neutral_of_residue_eq_one` its generic point is
   `j(d₂)` for some `d₂ ∈ D(K')`.
5. Then `k₁ = φ⁻¹(y) φ⁻¹(k₀) = j(d₂) φ⁻¹(k₀)` and `x = j(d₁ d₂) φ⁻¹(k₀)`.

## Provenance

The route is the strictly Henselian fixed-coset argument followed by smooth
lifting of a twisted fixed point over a smaller Henselian ring and the relative
identity component, as an extension of step (1) of the proof of Lemma 5.7(i) of
J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales* (manuscript, pp. 65–66), where the integral factor is obtained over
the maximal unramified extension.
