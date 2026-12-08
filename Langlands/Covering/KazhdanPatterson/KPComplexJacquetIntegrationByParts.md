# Integration by parts in the Jacquet integral

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`).

## The phase and the functional `jac`

- `adjSum x` is the sum of the coordinates at the adjacent roots `(i, i+1)`; `adjSumCLM` is the same
  map as a continuous real-linear map.
- `phaseRate v = -4πi Re(adjSum v)` and `phase x = exp(phaseRate x)`.
  `conj_complexStandardCharacter_adjSum`: `phase x = ē(adjSum x)` with
  `e(z) = exp(2πi(z + z̄))`, the character of the Jacquet integrand. `norm_phase`: `|phase x| = 1`.
  `hasFDerivAt_phase`, `fderiv_phase_apply`: `D phase(x)[v] = phase x · phaseRate v`, since
  `phaseRate` is real-linear (`phaseRateCLM`).
- `jac φ = ∫ phase(x) φ(x) dx` for the coordinate measure `coordMeasure r` (an additive Haar measure,
  instance `coordMeasure_isAddHaarMeasure`). `kpComplexCoordinateJacquetIntegral_eq_jac`: the
  Jacquet integral of `f` is `jac (nPic f)`.
- `integrable_phase_mul_iff`, `jac_add`: `phase · φ` is integrable exactly when `φ` is, and `jac`
  is additive on integrable functions.

## Integration by parts

`jac_mul_fderiv`: for differentiable `f`, `Φ` and a constant direction `v`, if the three functions
involved are integrable, then

`jac (f · DΦ[v]) = -jac ((Df[v] + phaseRate(v) f) · Φ)`.

This is Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` applied to `phase · f` and
`Φ`, using the derivative of the phase.

For a vector field `y`, `divR y x` is its real divergence: the sum over the coordinates `p` of the
derivatives of `Re y_p` along `basisVec p` and of `Im y_p` along `i · basisVec p`
(`basisVec p` is the `p`-th unit vector; `eq_sum_basisVec` and `clm_apply_eq_sum` expand a vector
and a real-linear map in the real basis).

`jac_mul_fderiv_field`: let `f` be a polynomial of weight at most `W₁` and `y` a vector field
whose components are polynomials of weight at most `W₂`. Let `Φ` be real differentiable on the
coordinate space, and suppose `g · Φ` and `g · DΦ[v]` are integrable for every polynomial `g`
of weight at most `W₁ + W₂` and every constant `v`. Then

`jac (f · DΦ[y]) = -jac ((Df[y] + f · divR y + phaseRate(y) · f) · Φ)`.

Proof: write `DΦ(x)[y x] = ∑_p (Re y_p(x) DΦ(x)[e_p] + Im y_p(x) DΦ(x)[i e_p])` and apply
`jac_mul_fderiv` to each term, with the polynomial coefficients `Re y_p · f` and `Im y_p · f`
(real differentiable as polynomials in the coordinates and their conjugates; `Φ` by hypothesis).
These have weight at most `W₁ + W₂` by `re_mem_wS` and `im_mem_wS`, and so do their derivatives
along constant directions (`fieldDeriv_const_mem_wS`), which gives the integrability hypotheses.
The terms recombine by the Leibniz rule.
