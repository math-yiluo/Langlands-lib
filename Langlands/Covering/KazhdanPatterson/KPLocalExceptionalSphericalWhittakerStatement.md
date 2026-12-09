# Whittaker functionals of the exceptional representation on the spherical vector

The module `Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement`
defines, at a place `v` of a number field cover, the smooth induced functions on the local cover,
the long intertwining integral and the coefficient functions of the Whittaker functionals that
vanish on its kernel. It states Theorem I.4.2 of Kazhdan and Patterson at `h = 1`, combined with
Proposition I.2.4, at almost all places of the number field cover of `KPThetaWhittakerStatement`:

`∑_{u ∈ H_v \ H̃_v} c_v(u) J_v(u) = T_v c_v(1)`.

The file states the property and does not prove it. In the adelic calculation of
`KPThetaWhittakerPlaceCorrectionStatement` the identity applies to `c_v(u) = c'(η ι_v(u))` once the
local kernel condition is established for this function; then `c_v(1) = c'(η)`.

## Sources

- Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984):
  - §I.1, p. 58: the principal series `V(ω')` of the local cover, induced from a character `ω'` of
    a maximal abelian subgroup `H̃_*` of the torus preimage `H̃`, with the Borel half modulus
    `δ_B^{1/2}` (the `μ` of p. 58);
  - Proposition I.2.4, p. 63: the intertwining operators `I_w f(g) = ∫ f(w⁻¹ n g) dn` and their
    value on the normalized spherical vector, a product of ratios of local L-factors;
  - §I.3, p. 76, and §I.4, p. 85: for a function `c` on `H̃` with
    `c(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c(η)` (`h ∈ H̃_*`, `η ∈ H̃`), the functional
    `λ(c) = ∑_{η ∈ H̃_* \ H̃} c(η) λ_η` on `V(ω')`; when it vanishes on the kernel of `I_{w₀}` it
    descends to a Whittaker functional `Λ(c)` on the exceptional representation `V₀(ω')`, the
    image of `I_{w₀}`, with `Λ(c)(I_{w₀} φ) = λ(c)(φ)`;
  - Theorem I.4.2, p. 87: the value of `Λ(c)` on the translates of the normalized spherical vector
    `v₀` of `V₀(ω')`, which at `h = 1` is `Λ(c)(v₀) = c(1)`; it assumes `|n| = 1`, a character `ψ`
    of conductor `𝒪`, `ω` unramified, the canonical lift `K*` of the maximal compact subgroup, and
    `ω'` normalized by being trivial on `H̃_* ∩ K*`.
- Kazhdan–Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985), p. 419: the
  combination of Theorem I.4.2 with Proposition I.2.4, giving the factor
  `T_v = (1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^{r−1}`.

## Notation

The notation is that of `KPThetaWhittakerPlaceFibreStatement.md` and
`KPLocalSphericalJacquetIntegral.md`. `G̃_v = (D.localCocycle v).Extension` is the local cover at
`v`, `H̃_v = kpLocalTorusPreimage D v` the preimage of the diagonal torus, `H v` the member at `v`
of a maximal abelian family `H` (`IsKPLocalMaximalAbelianFamily`), and
`χ_v = kpLocalSphericalCharacter D H hB ω' v` the restriction to `H v` of `ω'` times the Borel half
modulus. `kpLocalLiftedUnipotent D hA v` is the canonically lifted upper unitriangular group
`Ñ_v`, `ñ_v = kpLocalUpperUnipotentLift D hA v`, and `w̃₀` is
`sectionMap (D.localCocycle v) (permGL (F v) Fin.revPerm)`, the lift of the long Weyl element
used in `kpLocalJacquetIntegral`. `IsKPPlaceHaar v μv` means that `μv` is a Haar measure on `K_v`
with `μv(𝒪_v) = 1`, and `T_v = kpWhittakerCorrection r {v}`, which at a finite place is
`∏_{k=1}^{r-1} (1 + q_v⁻¹ + ⋯ + q_v^{-k})`, the factor of p. 419.

## Definitions

- `kpLocalInducedFunctions D hA v H χ`, for a subgroup `H` of `G̃_v` and `χ : H →* ℂˣ`: the
  functions `φ : G̃_v → ℂ` with `φ(m u g) = χ(m) φ(g)` for `m ∈ H`, `u ∈ Ñ_v`, `g ∈ G̃_v`, that are
  right invariant under some open subgroup of `G̃_v`. For `H = H v` and `χ = χ_v` this is the space
  `V(ω'_v)` of §I.1.
- `kpLocalLongIntertwiningIntegral D hA v μv φ g`: the Bochner integral
  `I_v(φ)(g) = ∫ φ(w̃₀⁻¹ ñ_v(1 + Y) g) dY` over the coordinates `Y` of `N(K_v)` indexed by
  `permutationInversions r w₀⁻¹`, for the product of copies of `μv`; the integral of
  Proposition I.2.4 for `w = w₀`.
- `IsKPLocalLongKernelCoefficient D hA v μv ψv H χ c`, for `c : G̃_v → ℂ`: for every
  `φ ∈ kpLocalInducedFunctions D hA v H χ` with `I_v(φ)(g) = 0` for all `g`,
  `∑ᶠ_x c(u_x) J_v(φ)(u_x) = 0`, where `x` runs over the right cosets of `H` in `H̃_v`
  (`QuotientGroup.rightRel (H.subgroupOf (kpLocalTorusPreimage D v))`), `u_x = Quotient.out x`,
  and `J_v = kpLocalJacquetIntegral D hA v μv ψv`. This is the condition of §I.4 that the
  functional `λ(c)` vanishes on the kernel of `I_{w₀}`; together with the transformation law
  `c(m u) = χ(m)⁻¹ c(u)` for `m ∈ H`, imposed separately in the statement, it makes `λ(c)` descend
  to a Whittaker functional `Λ(c)` of the exceptional representation.

## `KPLocalExceptionalSphericalWhittakerProperties`

`KPLocalExceptionalSphericalWhittakerProperties D c hA σ ε` takes an exceptional quasicharacter
`ω` (`IsKPEisensteinCharacter`, `IsKPEisensteinExponent`, `IsKPAdelicExceptionalCharacter`), a
maximal abelian family `H` with `hc` and `hB`, a character `ω'` of `kpAdelicLocalProduct D H`
with `IsKPStarCharacter`, and a continuous character `ψ` of `𝔸_K`, trivial on `K` and nontrivial.
It asserts a finite set `S₀` of places such that for every place `v ∉ S₀`, every `μv` with
`IsKPPlaceHaar v μv` and every `c_v : G̃_v → ℂ` with

- `c_v(m u) = χ_v(m)⁻¹ c_v(u)` for `m ∈ H v` and `u ∈ H̃_v`, and
- `IsKPLocalLongKernelCoefficient D hA v μv ψ_v (H v) χ_v c_v`, with `ψ_v = ψ ∘ kpAdeleSingle v`,

the finite sum over the right cosets of `H v` in `H̃_v`, at the representatives `Quotient.out`,
satisfies

`∑ᶠ_x c_v(u_x) J_v(u_x) = T_v c_v(1)`,

where `J_v(u) = kpLocalJacquetIntegral D hA v μv ψ_v φ_v u` for the spherical vector
`φ_v = kpLocalSphericalVector D hA v (H v) χ_v`.

`KPLocalExceptionalSphericalWhittakerStatement` asserts the property on the number field cover
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of
`KPThetaWhittakerStatement`, with its rational lift, for topologies on the local covers making them
topological groups in which the lifted levels are open at almost all places and the projections
are local homeomorphisms, and for every injective `ε : rootsOfUnity n K →* ℂˣ`. These are the
hypotheses of `KPThetaWhittakerPlaceCorrectionStatement` that concern the local covers; the
statement takes no measure on `𝔸_K`.

## Relation to the source

The transformation law `c_v(m u) = χ_v(m)⁻¹ c_v(u)` is the one for which each summand
`c_v(u) J_v(φ)(u)` depends only on the coset `H v u`: for `φ` induced from `χ_v`,
`J_v(φ)(m u) = χ_v(m) J_v(φ)(u)`; it is the law `c(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c(η)` of §I.3 and
§I.4, since `χ_v` includes the half modulus. The functional `φ ↦ ∑_x c_v(u_x) J_v(φ)(u_x)` is the
functional `λ(c_v)` of §I.4 on `V(ω'_v)`. When it vanishes on the kernel of `I_{w₀}` it descends to
the Whittaker functional `Λ(c_v)` on the image `V₀(ω'_v)`, with `Λ(c_v)(I_{w₀} φ) = λ(c_v)(φ)`, and
Theorem I.4.2 at `h = 1` gives `Λ(c_v)(v₀) = c_v(1)` for the normalized spherical vector `v₀` of
`V₀(ω'_v)`. By Proposition I.2.4, `I_{w₀}` maps the normalized spherical vector `φ_v` of `V(ω'_v)`
to `T_v v₀` at the exceptional point, so `λ(c_v)(φ_v) = Λ(c_v)(T_v v₀) = T_v c_v(1)`; this is the
computation of the *Corrections*, p. 419. The set `S₀` removes the places where the hypotheses of
Theorem I.4.2 fail: the archimedean places, the places dividing `n`, the places where `ψ_v` is not
of conductor `𝒪_v`, the places where the lifted level is not the canonical lift `K*_v` of the
maximal compact subgroup, and the places where `ω'` is not trivial on the intersection of `H v`
with `K*_v`.

For an exceptional `ω` the character `χ_v` lies in the cone of absolute convergence of the long
intertwining integral and of the Jacquet integrals, so on `kpLocalInducedFunctions D hA v (H v) χ_v`
the Bochner integrals `I_v` and `J_v` are the absolutely convergent integrals of the source. The
kernel of `I_v` does not depend on the choice of the Haar measure or of the lift of `w₀`.
