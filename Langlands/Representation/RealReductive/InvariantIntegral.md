# The ρ-cover, the Weyl denominator and Harish-Chandra's invariant integral

Module `Langlands.Representation.RealReductive.InvariantIntegral`, namespace
`Langlands.RealReductive.RealReductiveGroup`. Let `R : RealReductiveGroup 𝔸 G` be a linear real
reductive group (module `Langlands.Representation.RealReductive.Basic`) with Lie algebra
`𝔤 = R.lieAlgebra` and the group `⁰G = R.zeroGroup`. The module uses the complexification
`𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤` and the complexified adjoint action `R.complexAdjoint`
of the module `Langlands.Representation.RealReductive.InnerType`, the Cartan subgroups
`H = R.cartanSubgroup 𝔥 ≤ ⁰G` of the module `Langlands.Representation.RealReductive.Cartan`
(`h ∈ H` exactly when `Ad(h)` fixes every element of `𝔥`), and the orbital integral
`cartanOrbitalIntegral 𝔥 ν h f` over `H\⁰G` of the module
`Langlands.Representation.RealReductive.WeylIntegrationStatement`, which it imports.

The definitions are the item D14.2 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP14). They are the
normalizing factors and the invariant integral `F_f^H` of Harish-Chandra in the form of Knapp
1986, Chapter XI, printed p. 402 (with the definitions of §X.3, printed p. 349), without the
integrality hypothesis on `ρ` made there.

## Definitions

Throughout, `𝔥` is a Lie subalgebra of `𝔤`, `H = R.cartanSubgroup 𝔥`, and functionals on `𝔥`
are `ℝ`-linear maps `α : 𝔥 → ℂ`. Such maps are the restrictions of the `ℂ`-linear functionals
on `𝔥_ℂ = ℂ ⊗_ℝ 𝔥`, since `𝔥_ℂ` is spanned over `ℂ` by the elements `1 ⊗ Y`.

### Roots

- `R.cartanRootSpace 𝔥 α : Submodule ℂ 𝔤_ℂ`, the intersection over `Y ∈ 𝔥` of the kernels of
  `ad(1 ⊗ Y) − α(Y)`. By `mem_cartanRootSpace`, `X` lies in it exactly when
  `[1 ⊗ Y, X] = α(Y) X` for all `Y ∈ 𝔥`: it is the root space `𝔤_α` of the complex-linear
  extension of `α` to `𝔥_ℂ`.
- `R.IsCartanRoot 𝔥 α`: `α ≠ 0` and `𝔤_α ≠ 0`. When `𝔥` is a Cartan subalgebra these are the
  roots of `(𝔤_ℂ, 𝔥_ℂ)`.
- `R.IsRealCartanRoot 𝔥 α`: a root whose values on `𝔥` are real;
  `R.IsImaginaryCartanRoot 𝔥 α`: a root whose values on `𝔥` are purely imaginary.
- `R.IsCartanPositiveSystem 𝔥 P`, for a finite set `P` of functionals: every root lies in `P`
  or in `−P`, and every element of `P` is a root; no `α ∈ P` has `−α ∈ P`; and `α + β ∈ P`
  whenever `α, β ∈ P` and `α + β` is a root.

### Characters of `H`

- `complexAdjoint_tmul_of_mem_cartanSubgroup`: for `h ∈ H` and `Y ∈ 𝔥`,
  `Ad(h)(1 ⊗ Y) = 1 ⊗ Y`.
- `complexAdjoint_mem_cartanRootSpace`: for `h ∈ H`, `Ad(h)` maps `𝔤_α` into itself, for every
  functional `α`.
- `R.cartanRootAction 𝔥 α : H →* Module.End ℂ 𝔤_α`, the restriction of `Ad(h)` to `𝔤_α`.
- `R.cartanRootCharacter 𝔥 α : H →* ℂˣ`, `ξ_α(h) = det(Ad(h)|_{𝔤_α})`. When `α` is a root of a
  Cartan subalgebra, `𝔤_α` is one-dimensional, so `ξ_α(h)` is the scalar by which `Ad(h)`
  acts on `𝔤_α`. When `𝔤_α = 0` the determinant is `1`.
- `R.rhoSquareCharacter 𝔥 P = ∏_{α ∈ P} ξ_α : H →* ℂˣ`, the character `ξ_{2ρ}` for
  `2ρ = Σ_{α ∈ P} α`.

### The ρ-cover

- `R.rhoCover 𝔥 P : Subgroup (H × ℂˣ)`, the set `H̃ = {(h, z) : z² = ξ_{2ρ}(h)}` of pairs.
  `mem_rhoCover` unfolds membership. The module proves that it is a subgroup, and
  `neg_mem_rhoCover` proves that `(h, −z) ∈ H̃` when `(h, z) ∈ H̃`. The function
  `ξ_ρ(h, z) = z` is a square root of `ξ_{2ρ}` on `H̃`. Each `h ∈ H` has exactly the two
  preimages `(h, ±z)` in `H̃`, `±z` the square roots of `ξ_{2ρ}(h) ≠ 0`; the module does not
  state this.
- `R.rhoCoverTransfer 𝔥 P P' : H × ℂˣ → H × ℂˣ`, `(h, z) ↦ (h, z ∏_{α ∈ P' \ P} ξ_α(h))`.

### The invariant integral

- `R.weylDenominator 𝔥 P : H̃ → ℂ`, `Δ(h, z) = z ∏_{α ∈ P} (1 − ξ_α(h)⁻¹)`.
- `R.realRootSign 𝔥 P : H → ℝ`, `ε_R(h)`, the sign (`−1`, `0` or `1`) of the real part of
  `∏_{α ∈ P real} (1 − ξ_α(h)⁻¹)`, the product over the real roots in `P`.
- `R.invariantIntegral 𝔥 P ν f : H̃ → ℂ`, for a measure `ν` on `H\⁰G` (the space
  `LeftQuotient H` of right cosets) and `f : ⁰G → ℂ`:
  `F_f^H(h, z) = ε_R(h) Δ(h, z) · cartanOrbitalIntegral 𝔥 ν h f`.
- `invariantIntegral_neg`: `F_f^H(h, −z) = −F_f^H(h, z)`.

By the quotient convention of the module
`Langlands.Representation.RealReductive.WeylIntegrationStatement` (`gH ↦ H g⁻¹` identifies
`⁰G/H` with `H\⁰G`), when `H` centralizes `h` and the integrand is `ν`-integrable,
`cartanOrbitalIntegral 𝔥 ν h f = ∫_{⁰G/H} f(g h g⁻¹) dġ` for the measure on `⁰G/H`
corresponding to `ν`, so that
`F_f^H(h̃) = ε_R(h) Δ(h̃) ∫_{⁰G/H} f(g h g⁻¹) dġ`, the formula of the design note.

## What the module proves and what it does not

The module proves the facts listed above: `mem_cartanRootSpace`, that `Ad(h)` for `h ∈ H`
fixes `1 ⊗ Y` for `Y ∈ 𝔥` and preserves each `𝔤_α`, that `rhoCover` is a subgroup closed
under `(h, z) ↦ (h, −z)`, and `invariantIntegral_neg`. It proves no analytic property of
`F_f^H`: neither convergence of the orbital integral nor smoothness, which are the subject of
the item S14.3 of the design note. The following facts of the design note are
mathematics that the module neither states nor proves.

- **`|ε_R Δ| = |D|^{1/2}`** for a θ-stable Cartan subalgebra `𝔥` and a positive system `P`,
  where `D = R.weylDiscriminant` (module `Langlands.Representation.RealReductive.Regular`),
  `D(h) = det((1 − Ad h)|_{𝔤/𝔥})` for `h ∈ H`. Pair each root `α ∈ P` with `−α`. The
  root spaces `𝔤_α` and `𝔤_{−α}` are dual under the Killing form, which `Ad(h)` preserves, so
  `ξ_{−α} = ξ_α⁻¹`, and `𝔤_ℂ = 𝔥_ℂ ⊕ ⊕_α 𝔤_α` with one-dimensional root spaces. Since
  `|z|² = |ξ_{2ρ}(h)| = ∏_{α ∈ P} |ξ_α(h)|` and `|ε_R(h)| = 1` where `Δ(h̃) ≠ 0`,
  `|ε_R(h) Δ(h̃)|² = ∏_{α ∈ P} |ξ_α(h)| |1 − ξ_α(h)⁻¹|²
  = ∏_{α ∈ P} |(1 − ξ_α(h))(1 − ξ_α(h)⁻¹)| = |det((1 − Ad h)|_{𝔤_ℂ/𝔥_ℂ})| = |D(h)|`.
  This is the computation behind the comparison with Knapp's Proposition 5.27 on the page of
  `Langlands.Representation.RealReductive.WeylIntegrationStatement`.
- **Independence of the positive system.** For two positive systems `P`, `P'` one has
  `P \ P' = −(P' \ P)`, so `ρ' − ρ = Σ_{α ∈ P' \ P} α` and, by `ξ_{−α} = ξ_α⁻¹`,
  `ξ_{2ρ'} = ξ_{2ρ} · (∏_{α ∈ P' \ P} ξ_α)²`. Hence `rhoCoverTransfer 𝔥 P P'` maps the ρ-cover
  of `P` onto that of `P'`; this is how the design note identifies the covers. The module
  defines the map on `H × ℂˣ` and does not prove this.
- For a real root `α`, `ξ_α(h)` is real (Knapp 1986, §X.3, printed p. 349, and the Problems
  of Chapter X), so the product in `ε_R` is real. The definition takes the real part, so it
  is a real sign in any case.

### Scope of the definitions

The design note states D14.2 for `R` with connected real points, a θ-stable Cartan subgroup
`H`, a positive system `Φ⁺` of the roots of `(𝔤_ℂ, 𝔥_ℂ)`, `f` in the Harish-Chandra Schwartz
space `𝒞(⁰G)`, regular `h`, and the quotient measure of the Weyl integration formula (item
S14.2). The Lean definitions are more general, and these hypotheses are left to the
statements that use them.

- They take any Lie subalgebra `𝔥` and any finite set `P` of functionals.
  `IsCartanPositiveSystem` records what a positive system is but is not a hypothesis of
  `rhoCover`, `weylDenominator` or `invariantIntegral`.
- They take any `f : ⁰G → ℂ` and any measure `ν` on `H\⁰G`. The orbital integral is a
  Bochner integral, which is `0` when the integrand is not `ν`-integrable.
- They are defined at every point of the cover `H̃` of `P`, for every finite set `P`. In
  the setting of D14.2 (connected real points, `𝔥` a θ-stable Cartan subalgebra, `P` a
  positive system of the roots of `(𝔤_ℂ, 𝔥_ℂ)`) one has `|Δ(h̃)|² = |D(h)|` at every point
  `h̃ = (h, z)` of that cover (the computation above without the factor `ε_R`, which uses
  that `P` contains exactly one root of each pair `±α`). There `Δ(h̃) = 0` exactly when `h`
  is singular, and at such points the formula gives `0`, whatever the orbital integral.
  Without these hypotheses this fails: for the diagonal torus of `SU(2)` and `P = ∅`, the
  empty products give `Δ(1, 1) = ε_R(1) = 1`, so `F_f(1, 1)` is the orbital integral at the
  singular point `1` (equal to `1` for `f = 1` and the probability measure on the
  quotient). The sources differ on the domain of `F_f^H`. Knapp (§X.3, printed
  p. 349) and the item D14.2 of the design note take the regular `h`, where `D(h) ≠ 0`.
  Wallach (7.4.8, printed p. 249) takes every `h ∈ H` at which the orbital integral
  converges absolutely, a set that can contain singular points: for the compact group
  `SU(2)`, its diagonal torus, `h = 1` and `f = 1`, the integral over the compact quotient
  converges while every root character is `1` at `h = 1`. At such a point Wallach's formula
  also gives `0`, because his factor `Δ_H(h)` vanishes there. The extensions of `F_f^H` in
  the items S14.3 and S14.4 of the design note are extensions from the regular set, and their
  values at singular points need not be the value `0` of this formula.
- When `H` does not centralize `h` the orbital integral is `0` by the convention of
  `cartanOrbitalIntegral`. Under connected real points a θ-stable Cartan subgroup is abelian
  (item S14.1(b) of the design note), so this case does not occur for `h ∈ H`.

## Sources and comparison

- Knapp, *Representation Theory of Semisimple Groups* (1986), §X.3, printed p. 349: the roots
  of `(𝔱_ℂ, 𝔤_ℂ)` are real, imaginary or complex according as their values on `𝔱` are real,
  imaginary or neither (the module's `IsRealCartanRoot` and `IsImaginaryCartanRoot`); for a
  positive system `Δ⁺`, `D(h) = ξ_δ(h) ∏_{α ∈ Δ⁺} [1 − ξ_α(h)⁻¹]`,
  `D'_R(h) = ∏_{α ∈ Δ_R⁺} [1 − ξ_α(h)⁻¹]`, `ε_R(h) = sgn D'_R(h)`, and
  `F_f^{G/T}(h) = ε_R(h) D(h) ∫_{G/T} f(x h x⁻¹) dx*` for `f ∈ C_c^∞(G)` and `D(h) ≠ 0`.
  These are `weylDenominator`, `realRootSign` and `invariantIntegral`, with `ξ_δ(h)` replaced
  by the coordinate `z` of the ρ-cover. On p. 349 the half sum `δ` is analytically integral
  because `G^ℂ` is simply connected; Chapter XI, printed p. 402, defines the same
  `F_f^{G/T}` assuming that `G` lies in a simply connected complexification or at least
  that half the sum of the positive roots is analytically integral on `G^ℂ`, so that `ξ_δ`
  is a character of `T`. Under that hypothesis
  `(h, ε) ↦ (h, ε ξ_δ(h))` is an isomorphism `T × {±1} ≅ T̃`, and `F_f^{G/T}` is `F_f^H` at
  `(h, ξ_δ(h))`.
- Wallach, *Real Reductive Groups I* (1988), 7.4.8, printed pp. 248–249, also assumes that
  `ρ` is integral for every Cartan subgroup. He takes a positive system `Φ⁺` such that
  `ᾱ ∈ Φ⁺` whenever `α ∈ Φ⁺` and `ᾱ ≠ −α` (the bar is complex conjugation relative to `𝔤`,
  so `ᾱ = α` for the real roots and `ᾱ = −α` for the imaginary roots), sets
  `Σ = {α ∈ Φ⁺ : ᾱ ≠ −α}` and
  `Δ_H(h) = h^ρ ∏_{α ∈ Φ⁺ − Σ} (1 − h^{−α}) |∏_{α ∈ Σ} (1 − h^{−α})|`, and defines
  `F_f^H(h) = Δ_H(h) ∫_{G/H} f(g h g⁻¹) dgH` (7.4.8 (1)) for `f ∈ 𝒞(G)`. For such `Φ⁺` this
  is Knapp's normalization: the complex roots in `Σ` come in pairs `α ≠ ᾱ` with
  `h^{ᾱ} = \overline{h^α}`, so their product `∏ |1 − h^{−α}|²` is nonnegative, and positive
  at regular `h`, while the product over the real roots is real with sign `ε_R(h)`; hence
  `Δ_H(h) = ε_R(h) Δ(h)` with `h^ρ` for `ξ_ρ`, at every `h ∈ H` (both sides are `0` at the
  singular `h`). The module's definitions do not require this condition on `P`.
- Wallach 1988, 0.2.1, printed pp. 4–5: root spaces of a Cartan subalgebra of a reductive
  complex Lie algebra, which are one-dimensional (0.2.1 (2), printed p. 5); 0.2.4, printed
  p. 6: systems of positive roots, the definition `IsCartanPositiveSystem` follows.
- Harish-Chandra's acceptable groups use the same device as the ρ-cover, as the design note
  records; the cover removes the integrality hypotheses of Knapp and Wallach.
