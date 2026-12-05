# Orthogonal coordinates along a unit vector and truncated contour shifts

The module `Langlands.Analysis.UnitLineOrthogonalCoordinates` works in the namespace
`Langlands.Analysis`. For a unit vector `u` of a finite-dimensional real inner product space
`E`, it writes each `y ∈ E` as `y = w + t u` with `w` in the orthogonal complement
`W = (ℝ ∙ u)ᗮ` and `t = ⟪u, y⟫`. These coordinates preserve volume, so an integral over the
closed ball `‖y‖ ≤ R` of `E` becomes an integral over the truncated tube
`{(w, t) : ‖w + t u‖ ≤ R}` of the module `TruncatedTubeShiftSimplePoles`. Combined with the
residue identity of that module, this gives the identity for moving the real part of an
integral over `{c u + i y : ‖y‖ ≤ R}` in the direction `u` across simple poles, with explicit
horizontal edge terms on the sphere `‖y‖ = R`.

Throughout, `W` carries the inner product of `E` and its volume measure (the Haar measure
giving the parallelepiped of an orthonormal basis measure `1`), `ℝ` carries Lebesgue measure,
and `W × ℝ` the product measure.

## Definitions

- `unitLineCoordinates u hu : ((ℝ ∙ u)ᗮ × ℝ) ≃ₗ[ℝ] E`, for `hu : ‖u‖ = 1`, is the linear
  equivalence `(w, t) ↦ w + t • u`. Its inverse is `y ↦ (y − ⟪u, y⟫ • u, ⟪u, y⟫)`
  (`coe_unitLineCoordinates_symm_fst`, `unitLineCoordinates_symm_snd`); write
  `(y_W, y_u)` for these two coordinates of `y`.
- `unitLineIsometry u hu : WithLp 2 ((ℝ ∙ u)ᗮ × ℝ) ≃ₗᵢ[ℝ] E` is the same map on the product
  with the `L²` inner product `⟪(w, t), (w', t')⟫ = ⟪w, w'⟫ + t t'`, as a linear isometric
  equivalence.

## Results

- `sub_inner_smul_mem_orthogonal`: for `‖u‖ = 1`, `y − ⟪u, y⟫ • u ∈ (ℝ ∙ u)ᗮ`.
- `unitLineCoordinates_apply`: `unitLineCoordinates u hu (w, t) = w + t • u`.
- `measurePreserving_unitLineCoordinates`: `unitLineCoordinates u hu` carries the product of
  the volume measures of `W` and `ℝ` to the volume measure of `E`.
- `measurableEmbedding_unitLineCoordinates`: it is a measurable embedding.
- `preimage_unitLineCoordinates_closedBall`: the preimage of the closed ball of radius `R`
  about `0` is `truncatedTube (fun w : W => (w : E)) u R`.
- `setIntegral_closedBall_eq_setIntegral_truncatedTube`: for `F : W × ℝ → ℂ`, the function
  `y ↦ F (y_W, y_u)` is integrable on the closed ball of radius `R` of `E` if and only if `F`
  is integrable on the truncated tube, and
  `∫_{‖y‖ ≤ R} F (y_W, y_u) dy = ∫_{(w, t) in the tube} F (w, t) d(w, t)`.
- `lineBallDiscriminant_orthogonal`, `lineBallLow_orthogonal`, `lineBallHigh_orthogonal`: for
  `w ∈ W` the discriminant of `‖w + t u‖ ≤ R` is `R² − ‖w‖²`, and the integration endpoints of
  `LineBallSliceIntegral` are `lineBallLow w u R = −√(R² − ‖w‖²)` and
  `lineBallHigh w u R = √(R² − ‖w‖²)`. Here `√` is `Real.sqrt`, which is `0` on negative
  numbers.
- `truncatedTube_subset_closedBall_prod`: the tube lies in `{‖w‖ ≤ R} × ℝ`, because
  `‖w + t u‖² = ‖w‖² + ‖t u‖²` for `w ⊥ u`.
- `restrict_prod_restrict_truncatedTube`: on the tube, the product of the restriction of the
  volume of `W` to its closed ball of radius `R` with Lebesgue measure agrees with the product
  of the full volumes.
- `setIntegral_closedBall_sub_eq_indexedResidues`. Let `R ≥ 0`, `b ≤ a`, `P` a finite index
  set, `q h : W → ℂ` for `h ∈ P`, and `g : W → ℂ → ℂ`. Write `ρ(w) = √(R² − ‖w‖²)` and
  `f w (s) = g w (s) / ∏_{h ∈ P} (s − q h w)`. Suppose that for almost every `w` with
  `‖w‖ ≤ R`: the map `h ↦ q h w` is injective on `P`; `b < Re (q h w) < a` and
  `Im (q h w) ≠ ±ρ(w)` for `h ∈ P`; and `g w` is complex differentiable on the closed
  rectangle `[b, a] × [−ρ(w), ρ(w)]`. Suppose that `y ↦ f y_W (a + y_u i)` and
  `y ↦ f y_W (b + y_u i)` are integrable on the closed ball of radius `R` of `E`, and that
  `E_±(w) = ∫_b^a f w (x ± ρ(w) i) dx` (`horizontalSegmentIntegral`) are integrable on the
  closed ball of radius `R` of `W`. Then

  `i ∫_{‖y‖ ≤ R} f y_W (a + y_u i) dy − i ∫_{‖y‖ ≤ R} f y_W (b + y_u i) dy
     = 2πi ∫_{‖w‖ ≤ R} ∑_{h ∈ P, −ρ(w) < Im (q h w) < ρ(w)} indexedPoleCoefficient (g w) P (q · w) h dw
       + (∫_{‖w‖ ≤ R} E_+(w) dw − ∫_{‖w‖ ≤ R} E_−(w) dw)`.

  Here `indexedPoleCoefficient (g w) P (q · w) h = g w (q h w) / ∏_{h' ∈ P, h' ≠ h} (q h w − q h' w)`.
  Only the indices with `q h w` strictly inside the rectangle enter the sum. For each of them
  `g w` is holomorphic near `q h w`, and with the injectivity of `h ↦ q h w` the coefficient
  is the residue of `f w` at `q h w` (a simple pole, or a removable singularity when
  `g w (q h w) = 0`). The hypotheses say nothing about `g w` near a point `q h w` outside the
  rectangle, and such indices do not occur in the sum.

  For `‖w‖ ≤ R` the horizontal edges at heights `±ρ(w)` consist of points
  `x u + i(w ± ρ(w) u)` for `x ∈ [b, a]`. Their imaginary parts have norm `R`,
  placing them on the boundary sphere of the truncation. The identity keeps their
  integrals as explicit terms.

## Proof

`unitLineCoordinates` is the composite of the volume-preserving identification
`WithLp.toLp : W × ℝ → WithLp 2 (W × ℝ)` (Mathlib's `WithLp.volume_preserving_toLp`) with the
linear isometric equivalence `unitLineIsometry`, which preserves volume by Mathlib's
`LinearIsometryEquiv.measurePreserving`. The isometry property is the computation
`⟪w + t u, w' + t' u⟫ = ⟪w, w'⟫ + t t'` for `w, w' ⊥ u` and `‖u‖ = 1`. A measure-preserving
measurable embedding transports set integrals and integrability on preimages
(`MeasurePreserving.setIntegral_preimage_emb`, `MeasurePreserving.integrableOn_comp_preimage`),
and the preimage of the ball is the tube; this gives
`setIntegral_closedBall_eq_setIntegral_truncatedTube`.

For the residue identity, both ball integrals are rewritten as tube integrals. The theorem
`setIntegral_truncatedTube_sub_eq_indexedResidues` (module `TruncatedTubeShiftSimplePoles`) is
applied with parameter space `W`, the measure of `W` restricted to its closed ball of radius
`R`, `v w = w` and direction `u`; by `restrict_prod_restrict_truncatedTube` its tube integrals
are the tube integrals for the full product measure. Its endpoints `lineBallLow w u R` and
`lineBallHigh w u R` are rewritten as `∓ρ(w)` by `lineBallLow_orthogonal` and
`lineBallHigh_orthogonal`, in the hypotheses and in the conclusion.

## Origin

The module is internal and prepares the contour shifts of Mœglin and Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`,
SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). In §II.2, printed
pp. 646–647 (PDF pp. 43–44), `∫_D^T` is the integral over `D ∩ {s : ‖Im s‖ ≤ 2T}` for the usual
norm. In §III.6, formula (3), printed p. 660 (PDF p. 57), such an integral over
`{s ∈ V(p) : Re s = λ}` is moved in a real direction and the residue formula is applied (cited
there as Langlands, 7.1). For a function `Φ` of `s` and real `λ`, put `E` the real vector space
of imaginary parts of the domain with the Euclidean inner product of `ℝ^m`, `u` a unit vector
of `E` giving the direction of motion, and `f w (z) = Φ(λ + z u + i w)` for `w ∈ W` and
`z ∈ ℂ`. Since `y = y_W + y_u u`, the integral `∫_{‖y‖ ≤ R} Φ(λ + c u + i y) dy` is the ball
integral of this module at real part `c`, with `R = 2T`. A polar hyperplane `α(s) = κ`, with
`α` a real linear form and `α(u) ≠ 0`, meets the complex line `z ↦ λ + i w + z u` in the
single point `z = (κ − α(λ) − i α(w)) / α(u)`, whose real part does not depend on `w`; this is
one possible pole location `q h w`, and the distinctness of these points is the injectivity
hypothesis. The condition `|Im (q h w)| < ρ(w)` says that the corresponding point of the
hyperplane has imaginary part of norm less than `R`.

MW count the integrals over the part of the boundary where `‖Im s‖ = 2T` among the
errors of their relation `=_T` (§II.2, p. 647). In that relation the difference is
a convergent integral `∫_D c(s) φ(s) conj(φ'(γ(conj s))) ds`. Here `D` is a
measured submanifold of `ℂ^m`, `γ ∈ GL(m, ℂ)`, and `c` is the restriction of a
holomorphic function. The conditions on `D` are `‖Im s‖ > T`, `‖Im γs‖ > T`
and that `Re s` and `Re γs` lie in a compact set independent of `T`. The
treatment of these integrals as `=_T` errors uses their automorphic integrands.

MW's measure `d_p s` is on `V°(p) ∩ ℝ^m` (§II.2, p. 646). They normalize it
by `d_p s · ∏ d(s_i − s_{i+1}) = d_{X(p)}s`, where the product runs over
all adjacent pairs that belong to a common interval and `d_{X(p)}s` is the measure on
`X(p) ∩ ℝ^m`. This latter space is given by `∑_i N_i s_i = 0`, and
`V°(p) ∩ ℝ^m` is its subspace on which all the within-interval differences
vanish. In §II.1, p. 644, ambient Lebesgue measure is
`d_{X(p)}s · d(∑_i N_i s_i)`. The measure `d_p s` is a positive constant
multiple of Euclidean volume on `V°(p) ∩ ℝ^m`. The results above use
Euclidean volumes for the ball and its slices, with their product
normalization.
