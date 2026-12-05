# Local insertion in the finite adelic similitude points

Module `Langlands.Shimura.Unitary.SimilitudeLocalInsertion`.

## Contents

### Tensor factorizations (namespace `Representation`)

Let `π ≃ (σ₁ ∘ f₁) ⊗ (σ₂ ∘ f₂)` be an equivalence of representations of `G` over a field,
where `σ_i` are representations of `H_i` and `f_i : G → H_i`.

* `tmul_apply_eq_smul_of_equiv_tprod`: suppose `π` is nonzero, `g ∈ G` has `f₁ g = x` and
  `f₂ g = 1`, and `π g` acts on `Ω ⊗ V` (for a commutative ring `Ω`) as the scalar `a`. Then
  `σ₁ x` acts on `Ω ⊗ U₁` as `a`. Through `e`, the element `g` acts on `U₁ ⊗ U₂` as
  `σ₁ x ⊗ 1`. `U₂` is nonzero because `π` is. Fix `u₂ ≠ 0` in `U₂` and a linear form `ℓ` with
  `ℓ(u₂) = 1`. The map `ψ = (1 ⊗ ℓ) : U₁ ⊗ U₂ → U₁` sends `u ⊗ u₂` to `u`. Applying the base
  change of `ψ ∘ e` to the hypothesis at `e⁻¹(u ⊗ u₂)` gives `1 ⊗ (σ₁ x)u = a(1 ⊗ u)`.
* `nontrivial_left_of_equiv_tprod`: if `π` is nonzero then the first factor is nonzero.
* `algHom_eq_of_tmul_apply_eq_smul`: let `g` act on `K' ⊗_k V` as the scalar `b` and on
  `Ω ⊗_k V` as the scalar `a`, for field extensions `K'`, `Ω` of `k` and a nonzero `V`. Then
  every `k`-embedding `ι : K' → Ω` sends `b` to `a`. Choose `v ≠ 0` and a linear form `φ`
  with `φ(v) ≠ 0`. Applying `ι ⊗ φ` to `g(1 ⊗ v) = b(1 ⊗ v)` and `1 ⊗ φ` to
  `g(1 ⊗ v) = a(1 ⊗ v)` gives `φ(g v) = ι(b) φ(v)` and `φ(g v) = a φ(v)` in `Ω`. Cancel `φ(v)`.

### Insertion at a prime (namespace `Langlands.Shimura.CentralSimpleUnitaryData`)

For the rational similitude group scheme `GG` of a central simple unitary datum `D`:

* `affinePointMap_finiteEvaluation_finite_ofPlace` and
  `affinePointMap_primeToFiniteRestriction_finite_ofPlace`: let an adelic point be a local
  point `x` at a finite place `q` and the identity elsewhere (`AdelicGroupPoints.ofPlace`).
  Then the `q`-component of its finite part is `x`. If `q = rationalPrimePlace p₀`, its
  restriction to the prime-to-`p₀` finite adeles is the identity.
* `adelicPointsContinuousEquiv_ofPlace_snd`, **local insertion**: a point `x` of the group
  scheme `GG` over `ℚ_{p₀}`, inserted at `p₀`, has as finite adelic component (through
  `D.adelicPointsContinuousEquiv : GG(𝔸) ≃ GG(ℝ) × GG(𝔸_f)`) the image of `x` (through
  `D.similitudePlacePointsEquiv`) under the inclusion `localInclusion p₀`, `x ↦ (x, 1)`, of
  `GG(ℚ_{p₀})` in `GG(𝔸_f) ≃ GG(ℚ_{p₀}) × GG(𝔸_f^{p₀})`. Both components are compared after
  `localSplit`: the `p₀`-component by the first lemma above and the naturality of the finite
  adelic points equivalence, the other component by the second lemma.
* `tmul_local_apply_eq_smul_of_localInclusion`: let `π_f ≃ π_p ⊗ π^p` along that
  decomposition with `π_f` nonzero. If `localInclusion p x` acts as the scalar `a` on
  `Ω ⊗ π_f`, then `x` acts as `a` on `Ω ⊗ π_p`. This is `tmul_apply_eq_smul_of_equiv_tprod`,
  since `(x, 1)` has components `x` and `1`.

### The central principal-series parameter (namespace `Langlands.Shimura.KottwitzDual`)

`algHom_principalSeriesParameter_cocharPoint_eq`. Setting: the Harris signature charts `C`
on `D` for Harris's CM-type section `Φ` of the CM field `F` over the imaginary quadratic `L`,
`n > 0`, a prime `p` unramified in `F`, `θ : ℂ → ℚ̄_p`, and `3 ≤ n` or a real place of `E`
other than `C.distinguished`. Let `m` be the local cocharacter of Harris's central weight
`harrisCMCentralWeight` (normed along the Frobenius permutation, as in `hm`) and `m(p)` its
point `c.cocharPoint m` in `G(ℚ_p)` for an unramified chart `c`. Let `π_f ≃ π_p ⊗ π^p` be a
nonzero representation of `GG(𝔸_f)` over `k`, with `k → ℂ`. Suppose the imaginary quadratic
scalars act through a Hecke character `ω` of `L`: for every finite place `u` of `L` and
`y ∈ L_u^×`, the point `D.clozelCMScalarIdeles L y` acts on `ℂ ⊗_k π_f` as `ω_u(y)`. Then for
every principal-series parameter `ξ` of `π_p` over `k̄` and every `k`-embedding
`emb : k̄ → ℂ`,

`emb(ξ(m(p))) = ω_u(N_{F_w/L_u}(ϖ_w)⁻¹)`,

where `w = harrisPlace p θ (Φ C.distinguished)` is the distinguished place of `F` above `p`,
`u` is the place of `L` below `w`, and `ϖ_w = primeUnit 𝔭 w` is the image of `p`
(`FiniteExtension.localUnitNorm` is the local norm).

Proof. The point `m(p)` is central in `G(ℚ_p)` (`norm_harrisCMCentralWeight_cocharPoint_commute`),
so it acts on `k̄ ⊗ π_p` as the scalar `ξ(m(p))`
(`UnramifiedChart.HasPrincipalSeriesParameter.apply_central`). Inserted at `p`, it is the
imaginary quadratic scalar idele of the inverse local norm of `ϖ_w` at `u`
(`ofPlace_cocharPoint_eq_clozelCMScalarIdeles`,
`Langlands.Shimura.Unitary.HarrisCMScalarFrameComparison`). By local insertion and the
hypothesis on `ω`, `localInclusion p (m(p))` acts on `ℂ ⊗ π_f` as `ω_u(N(ϖ_w)⁻¹)`, so by
`tmul_local_apply_eq_smul_of_localInclusion` `m(p)` acts on `ℂ ⊗ π_p` as this scalar. Since `π_p` is nonzero
(`nontrivial_left_of_equiv_tprod`), `algHom_eq_of_tmul_apply_eq_smul` compares the two
scalars through `emb`.

## Use

The module `Langlands.Shimura.PEL.RightFrame.HarrisClozelGoodPrimeRoots` uses the last
theorem for the central scalar `z` in `roots_map_kottwitzFramePolynomial_harrisCM`
(`Langlands.Shimura.Unitary.HarrisCMFrameRoots`).
