# Pure tensor decompositions with prescribed supports

Module `Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition`, namespace
`Langlands.HarmonicAnalysis.SchwartzBruhat`.

## Contents

- `cutoffFun hV f` and the linear map `cutoff hV : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat X`
  multiply a test function (a locally constant, compactly supported function `X → ℂ`) by the
  indicator of a clopen set `V`. `cutoff_apply` gives the values, `mem_of_cutoff_ne_zero` says
  a cut-off function vanishes outside `V`, and `cutoff_eq_self` says cutting off does not change
  a function whose nonzero values lie in `V`.
- `supportedIn U` is the submodule of test functions whose nonzero values lie in a set `U`
  (`mem_supportedIn`).
- `isClopen_univ_pi`: a finite product of clopen sets is clopen. `piTensor_cutoff`: cutting
  off a pure tensor `piTensor f = (x ↦ ∏_i f_i(x_i))` by a clopen box `∏_i V_i` is the pure
  tensor of the cut-off factors.
- `exists_isClopen_between`: in a zero-dimensional space, a compact subset `K` of an open set
  `U` lies in a clopen set `V ⊆ U`.
- `tsupport_eq_support`: the closed support of a test function is its support.
- `exists_piTensor_decomposition_of_support`: let `X_i` (`i` in a finite type) be locally
  compact, Hausdorff and totally disconnected, and `U_i ⊆ X_i` open. A test function `F` on
  `∏_i X_i` whose nonzero values lie in `∏_i U_i` is a finite sum `Σ_f c_f · piTensor (g_f)` of
  pure tensors whose factors `g_f i` vanish outside `U_i`.

## Proofs

`cutoff` is defined through `cutoffFun`, whose local constancy comes from Mathlib's
`LocallyConstant.indicator` and whose compact support is contained in that of `f`.

For the decomposition, the projections `K_i` of the support of `F` are compact (the support is
closed by `tsupport_eq_support` and compact) and lie in `U_i`. A locally compact, Hausdorff,
totally disconnected space is zero-dimensional, so `exists_isClopen_between` gives clopen sets
`K_i ⊆ V_i ⊆ U_i`: each point of `K_i` has a clopen neighbourhood inside `U_i` (Mathlib's
`exists_isClopen_mem_of_isOpen`), finitely many cover `K_i`, and their union is clopen. Cutting
`F` off by the clopen box `∏_i V_i` does not change it. By `span_piTensor` (module
`Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor`) the pure tensors span all test functions on
the product, so `F = Σ_f c_f · piTensor f` for a finitely supported `c`. Applying the cutoff and
`piTensor_cutoff` gives `F = Σ_f c_f · piTensor (i ↦ cutoff (V_i) (f i))`, whose factors vanish
outside `V_i ⊆ U_i`.

This is the standard fact that compactly supported locally constant functions on a product of
totally disconnected locally compact spaces are finite sums of products of such functions on
the factors, with the factor supports controlled by a clopen box between the support and the
open set.
