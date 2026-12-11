# The spin module of `𝔭 = i𝔲(n)` for `GL_n(ℂ)`

Module: `Langlands.Representation.RealReductive.ComplexSpinModule`, namespace
`Langlands.RealReductive.DiracGL`.

With the Hermitian frame `x_a = pFrameFin a` and the Clifford family
`γ = gam n = cliffordFamily (m := n * n)`:

* `cliffC Z = ∑_a tr(Z x_a) γ_a` is the complex-linear Clifford action of
  `𝔭_ℂ = 𝔤𝔩_n(ℂ)` (`cliffC_add`, `cliffC_smul`, `cliffC_pFrameFin`).
  `cliffC_anticomm`: `c(Z) c(W) + c(W) c(Z) = -2 tr(ZW)`, since
  `∑_a tr(Z x_a) tr(W x_a) = tr(ZW)` (`sum_trace_mul_trace`, from `complex_expansion_p`).
* `spinC Z = -¼ ∑_{a,b} tr([Z, x_a] x_b) γ_b γ_a` is complex linear in `Z`
  (`spinC_add`, `spinC_smul`, `spinC_sub`).
* `spinC_eq_spinMatrix`: for skew-Hermitian `Z`, `spinC Z = spinMatrix traceForm pFrameFin γ Z`,
  since `[Z, x_a]` is then Hermitian and `tr([Z, x_a] x_b)` is real, equal to
  `B([Z, x_a], x_b)` (`lie_skew_herm`, `trace_real_of_herm`).
* `spinC_lie`: `spinC [Z, W] = spinC Z spinC W - spinC W spinC Z` for all complex `Z`, `W`.
  Writing `Z = Z₁ + iZ₂`, `W = W₁ + iW₂` with skew-Hermitian parts (`skew_decomp`), both sides
  are complex bilinear and the skew-Hermitian case is
  `Langlands.RealReductive.DiracSpin.spinMatrix_lie` (skew-Hermitian matrices lie in the span of
  `kFrameFin` by `mem_span_kFrameFin`, and `lie_skew_skew` keeps brackets skew-Hermitian).
