# Compactness of `K_∞` on the slice `|ν| = 1`

Module `Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact`.

## Setting

`D : CentralSimpleUnitaryData E F A n` and Kottwitz's charts `C`; `G = G(ℝ)` is
`AlgebraInvolution.Points D.rationalInvolution ℝ`, the similitudes `g` of
`B = ℝ ⊗_ℚ A` with `g g* = ν(g)` for the multiplier `ν = multiplier σ`;
`K_∞ = D.archimedeanCentralizer C` is the centralizer of Kottwitz's homomorphism
`h₀ = D.realPositiveKottwitzHom C`, and `normOne σ` is the slice `ν² = 1`. Positivity of
`h₀` (`realPositiveKottwitzHom` is an `AlgebraInvolution.PositiveComplexHom`) says that the twisted involution
`τ(x) = h₀(i)⁻¹ x* h₀(i)` of `B` is positive: `tr_ℝ(τ(x) x) > 0` for `x ≠ 0`, where `tr_ℝ`
is the trace of left multiplication on `B` over `ℝ`.

## Contents

* `isCompact_setOf_eq_of_homogeneous`: in a proper real normed space, a continuous function
  `q` with `q x > 0` for `x ≠ 0` and `q (t x) = t² q x` has compact level sets (they are
  closed, and bounded because `q ≥ m ‖x‖²` with `m > 0` the minimum of `q` on the unit
  sphere).
* `regularTrace` (`y ↦ tr_ℝ(x ↦ y x)`) and `twistTraceForm D C x = tr_ℝ(τ(x) x)`, with
  `twistTraceForm_pos`, `twistTraceForm_smul` (homogeneity of degree two) and
  `regularTrace_algebraMap` (`tr_ℝ(r) = r · dim_ℝ B`).
* `twist_mul_self_of_mem`: for `g ∈ K_∞`, `τ(g) g = ν(g)`. Since `g` commutes with `h₀(i)`,
  `τ(g) = h₀(i)⁻¹ g* h₀(i) = g*`, and `g* g = ν(g)` by the similitude condition.
* `nontrivial_realTensor`: `B ≠ 0`.
* `multiplier_pos_of_mem_archimedeanCentralizer`: every `g ∈ K_∞` has `ν(g) > 0`, since
  `0 < tr_ℝ(τ(g) g) = ν(g) dim B` and `0 < tr_ℝ(τ(1) 1) = dim B`.
* `multiplier_eq_one_of_mem`: on `K_∞ ∩ {ν² = 1}` the multiplier is `1`.
* `isCompact_archimedeanCentralizer_inf_normOne`: `K_∞ ∩ normOne σ` is compact.

## Proof of compactness

Give `B` its module topology. The form `x ↦ tr_ℝ(τ(x) x)` is continuous, positive away from
`0` and homogeneous of degree two, so its level set `S` through `1` is compact, and so is its
image `S*` under the involution. `G` embeds as a closed subset of
`(B × Bᵐᵒᵖ) × (ℝ × ℝᵐᵒᵖ)` via `g ↦ ((g, g⁻¹), (ν, ν⁻¹))` (closed similitudes, closed
embedding of units). An element `g ∈ K_∞ ∩ normOne σ` has `ν(g) = 1`, hence
`tr_ℝ(τ(g) g) = tr_ℝ(1) = tr_ℝ(τ(1) 1)`, so `g ∈ S`, and `g⁻¹ = g* ∈ S*`. Thus
`K_∞ ∩ normOne σ` lies in the preimage of the compact set `(S × S*) × {(1, 1)}` and is
closed (an intersection of a centralizer in the Hausdorff group `G` with the closed slice),
hence compact.

## Origin

The positivity of `x ↦ h₀(i)⁻¹ x* h₀(i)` is the positivity condition on Kottwitz's
homomorphism `h₀` in Kottwitz, *Points on some Shimura varieties over finite fields*
(J. AMS 5, 1992); in the Library it is the certificate carried by
`AlgebraInvolution.PositiveComplexHom`. The argument through the positive trace form is the
usual proof that the elements `g` with `g* g = 1` for a positive involution form a compact
group.
