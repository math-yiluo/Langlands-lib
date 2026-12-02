# Automorphic forms on the Harris similitude group

The module `Langlands.Shimura.Unitary.SimilitudeAutomorphicForms` defines the space `𝒜(GG)` of
automorphic forms on the Harris similitude group `GG` of `D : CentralSimpleUnitaryData E K A n`
(with Harris's charts `C`), following Borel–Jacquet (1979, §1.3, printed p. 190, and §§4.1–4.2,
printed pp. 194–195), and its structure of `(𝔤_ℂ, K_∞) × GG(𝔸_f)`-module: `𝔤_ℂ` acts by right
derivatives, `K_∞` and `GG(𝔸_f)` by right translation.

## Setting

`σ = D.rationalInvolution`; `GG(ℚ) = σ.similitudes`, `GG(ℝ) = σ.Points ℝ`,
`GG(𝔸_f) = σ.FiniteAdelicPoints`. `𝔤`, `𝔤_ℂ`, `K_∞ = D.archimedeanCentralizer C` (the centralizer
of Kottwitz's `h₀(ℂ)`) and `Ad` are those of the module `SimilitudeArchimedean`. The space `𝒮`
of functions on `GG(ℝ) × GG(𝔸_f)` smooth in the archimedean variable, the action `R(x)` of
`x ∈ 𝔤_ℂ` by right derivatives, the action of the centre `Z(𝔤_ℂ)` of `U(𝔤_ℂ)` and the right
translations are those of `SimilitudeAdelicSmoothFunctions`.

## The definition

Borel–Jacquet (§4.2, printed pp. 194–195) call a smooth function `f` on `G(𝔸)` an automorphic
form when (a) `f(γ x) = f(x)` for `γ ∈ G(F)`, (b) `f * ξ = f` for a simple element
`ξ = ξ_∞ ⊗ ξ_f` of the Hecke algebra, (c) an ideal of finite codimension of `Z(𝔤_∞)` annihilates
`f`, and (d) `x ↦ f(x y)` is slowly increasing for each `y ∈ G(𝔸_f)`; they note that one may take
`ξ_f = ξ_L`, the idempotent of a compact open subgroup `L`, and `f * ξ_L = f` means that `f` is
right invariant under `L` (§3.2, printed p. 194). By §1.5(1) (printed p. 190), `f * ξ_∞ = f` for
an idempotent `ξ_∞` amounts to finiteness of the right translates under the compact group
`K_∞`.

The module defines four subspaces of `𝒮`, its conditions (a)–(d); Borel–Jacquet's (b) is split
into the module's (b) and (c), Borel–Jacquet's (c) is the module's (d), and Borel–Jacquet's
growth condition (d) is not imposed:

- (a) `D.rationalInvariants`: `φ(γ p) = φ(p)` for every `γ ∈ GG(ℚ)`, embedded diagonally by
  `D.rationalDiagonal`.
- (b) `D.levelInvariants`: there is a compact open subgroup `L` of `GG(𝔸_f)` (a
  `CompactOpenLevel`, module `Langlands.Shimura.Levels`) with `ρ(u) φ = φ` for every `u ∈ L`,
  i.e. `φ(x, y u) = φ(x, y)`. It is a subspace: `0` is invariant under a compact open subgroup
  obtained from van Dantzig's theorem (the Library's
  `Langlands.Topology.LocallyProfiniteProof.vanDantzig` with
  `AlgebraInvolution.isLocallyProfinite_finiteAdelicPoints`), and a sum is invariant under the
  intersection of two compact open subgroups.
- (c) `D.archimedeanFiniteVectors C`: `φ` is right `K_∞`-finite, i.e. its right translates
  `ρ(k) φ`, `k ∈ K_∞`, span a finite-dimensional space
  (`Langlands.FiniteVectors.IsFiniteVector` for `D.archimedeanTranslation C`, right translation
  restricted to `K_∞`).
- (d) `D.centerFiniteVectors C`: `φ` is `Z(𝔤_ℂ)`-finite (`IsCenterFinite`), which by
  `isCenterFinite_iff_exists_ideal` means that an ideal of finite codimension of `Z(𝔤_ℂ)`
  annihilates `φ`.

`D.smoothAutomorphicForms C : Submodule ℂ 𝒮` is their intersection, and
`mem_smoothAutomorphicForms_iff` writes the four conditions out.

`D.automorphicForms C : Submodule ℂ (GG(ℝ) × GG(𝔸_f) → ℂ)` is the image of this intersection in
the space of all functions. `mem_automorphicForms_iff` states the definition: `f ∈ 𝒜(GG)` if and
only if `f` is smooth in the archimedean variable,

```text
f(γ p) = f(p)                     (γ ∈ GG(ℚ), p ∈ GG(ℝ) × GG(𝔸_f)),
f(x, y u) = f(x, y)               (u ∈ L, for some compact open subgroup L of GG(𝔸_f)),
```

and `f` is right `K_∞`-finite and `Z(𝔤_ℂ)`-finite. (`𝒜(GG)` is placed in the function space,
rather than inside `𝒮`, so that its endomorphisms form a ring for Lean's instance search, which
the Lie algebra action below needs.)

Comparison with Borel–Jacquet:

- **Smoothness.** Borel–Jacquet's smooth functions (§4.1, printed p. 194) are moreover
  continuous on `G(𝔸)` and locally constant in `y`. For `f ∈ 𝒜(GG)` invariant under `L`, the
  function is constant on each coset `y L`, an open set, uniformly in `x`, and `x ↦ f(x, y)` is
  `C^∞`, hence continuous; so `f` is locally constant in `y` and continuous on
  `GG(ℝ) × GG(𝔸_f)`. This argument is not formalized; the module imposes the conditions listed
  above.
- **`K_∞`.** Borel–Jacquet fix a maximal compact subgroup of `G_∞`. Here `K_∞` is Kottwitz's
  centralizer of `h` (Kottwitz 1992, printed p. 654), the group of the pair `(𝔤, K_∞)` in
  Matsushima's formula (printed p. 655); it contains the real scalars `ℝ^× ⊆ GG(ℝ)`, so it is not
  compact. Right `K_∞`-finiteness includes finiteness under right translation by the real
  scalars. For a `Z(𝔤_ℂ)`-finite function this part is automatic on the positive scalars: the
  scalar line `ℝ · 1` is central in `𝔤`, so its generator lies in `Z(𝔤_ℂ)`, and along it `f`
  satisfies a linear differential equation with constant coefficients, whose solutions have
  translates spanning a finite-dimensional space. This remark is not formalized.
- **Growth.** No growth condition is imposed, for any `D`. When `A` is a division algebra,
  `GG(ℚ) \ GG(𝔸)` is compact modulo the split centre `ℝ_{>0}`, and Borel–Jacquet's growth
  condition holds automatically for the functions satisfying the other conditions; this is not
  formalized.

## Stability

`𝒜(GG)` is stable under the three actions:

- **Right derivatives.** `smoothLie_mem_smoothAutomorphicForms`: `R(x)` preserves the four
  conditions for `x ∈ 𝔤_ℂ`. Condition (a): `R_X` commutes with left translation, since
  `γ x exp(tX) = γ (x exp(tX))` (`smoothDerivative_mem_rationalInvariants`). Condition (b):
  `R(x)` commutes with right translation by `GG(𝔸_f)`. Condition (c): the
  translates `ρ(k) R(x) φ = R(Ad(k) x) ρ(k) φ` lie in the image of the finite-dimensional space
  `𝔤_ℂ ⊗ ⟨ρ(K_∞) φ⟩` under `y ⊗ ψ ↦ R(y) ψ` (`smoothLie_mem_archimedeanFiniteVectors`;
  `finite_complexLieAlgebra`: `𝔤_ℂ` is finite-dimensional). Condition (d): `R(x)` commutes
  with `Z(𝔤_ℂ)`, so it maps the orbit span of `φ` onto that of `R(x) φ`.
- **Right translation by `K_∞`.** `realTranslation_mem_smoothAutomorphicForms`: for
  `k ∈ K_∞`, `ρ(k)` preserves (a) and (b) (right translation by `GG(ℝ)` commutes with left
  translation and with right translation by `GG(𝔸_f)`, `finiteTranslation_mul_realTranslation`),
  preserves (c), and preserves (d), which holds for every `k ∈ GG(ℝ)`:
  `z ρ(k) φ = ρ(k) (Ad(k⁻¹) z) φ`, and `Ad(k⁻¹)` preserves the centre
  (`realTranslation_mem_centerFiniteVectors`).
- **Right translation by `GG(𝔸_f)`.** `finiteTranslation_mem_smoothAutomorphicForms`: `ρ(h)`
  preserves (a); if `φ` is right invariant under `L`, then `ρ(h) φ` is right invariant under the
  compact open subgroup `L ∩ h L h⁻¹` (`CompactOpenLevel.heckeLevel L L h`,
  `finiteTranslation_mem_levelInvariants`); and `ρ(h)` commutes with the action of `K_∞` and with
  `Z(𝔤_ℂ)`, so it preserves (c) and (d).

## The `(𝔤_ℂ, K_∞) × GG(𝔸_f)`-module structure

- `D.automorphicToSmooth C : 𝒜(GG) →ₗ[ℂ] 𝒮` views an automorphic form as a smooth function
  (injective, `automorphicToSmooth_injective`), and `D.automorphicOperator C T hT` restricts an
  endomorphism `T` of `𝒮` preserving the automorphic forms to `𝒜(GG)`.
- `D.automorphicLie C : 𝔤_ℂ →ₗ⁅ℂ⁆ Module.End ℂ 𝒜(GG)`: the action of `𝔤_ℂ` by right
  derivatives, a Lie algebra homomorphism (`automorphicToSmooth_automorphicLie`).
- `D.automorphicKAction C : Representation ℂ K_∞ 𝒜(GG)`: right translation by `K_∞`
  (`automorphicToSmooth_automorphicKAction`).
- `D.automorphicFiniteAction C : Representation ℂ GG(𝔸_f) 𝒜(GG)`: right translation by
  `GG(𝔸_f)` (`automorphicToSmooth_automorphicFiniteAction`).
- `automorphicKAction_automorphicLie`: `ρ(k) R(x) = R(Ad(k) x) ρ(k)` for `k ∈ K_∞`, `x ∈ 𝔤_ℂ`;
  `automorphicFiniteAction_automorphicLie` and `automorphicFiniteAction_automorphicKAction`: the
  action of `GG(𝔸_f)` commutes with the other two.

The module proves the compatibility `ρ(k) R(x) ρ(k)⁻¹ = R(Ad(k) x)`. The remaining conditions of
a `(𝔤, K_∞)`-module, continuity of the `K_∞`-action on finite-dimensional invariant subspaces and
agreement of its derivative along `𝔨` with the action of `𝔨 ⊆ 𝔤_ℂ`, are not proved here; local
finiteness of the `K_∞`-action is condition (c) of the definition.

## Provenance

The definition follows Borel–Jacquet (1979): §1.3 and §1.5(1), printed p. 190 (left invariance,
the Hecke idempotent condition and `K`-finiteness, the ideal of finite codimension of `Z(𝔤)`), §3.2 and §4.1, printed p. 194 (right invariance under `L` and smoothness on
`G(𝔸)`), §4.2, printed pp. 194–195 (automorphic forms on `G(𝔸)`), with `K_∞` Kottwitz's
centralizer of `h` (Kottwitz 1992, printed p. 654) and without the growth condition, as
discussed above. Every property stated as proved is proved in the module.
