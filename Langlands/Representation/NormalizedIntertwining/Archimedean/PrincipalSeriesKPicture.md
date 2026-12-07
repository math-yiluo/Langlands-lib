# Restriction to `K` and flat identifications of inductions of character blocks

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesKPicture`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N` and blocks `π`. Write
`K = unitaryCompact F N` and `I(π, s)_K = inducedKFinite π s` for the `K`-finite functions of the
induced representation with parameter `s`. A family `χ` of characters `χ_i` of `GL_{n_i}(F)`
describes `π` as a family of character blocks when every `K`-finite function `v` of `π_i`
satisfies `v(g) = χ_i(g) v(1)` (hypothesis `hχ`), and the functions `χ_i` belong to the spaces
of `π_i` (hypothesis `hχmem`). A flat weight `h` (`FlatWeight` of the module
`Archimedean.PrincipalSeriesFlatSection`) has smooth real functions `L_l` on `GL_N(F)`, and the
function `h_t = exp(∑_l t_l L_l)` equals `1` on `K` and multiplies `I(π, s)_K` into
`I(π, s + t)_K` (`flat_mem_inducedKFinite`).

This is the classical compact picture of principal series: restriction to `K` identifies all
`I(π, s)_K` with one space of functions on `K`, compatibly with the action of `K`. On this space
the action of the Lie algebra depends affinely on `s`. In this module the identifications are
multiplications by the flat sections `h_{t - s}`.

## Definitions

- `kRestriction V : V →ₗ[ℂ] (K → ℂ)`, for a submodule `V` of functions on `GL_N(F)`: restriction
  of functions to `K`.
- `FlatWeight.shift χ hχ hχmem s t : I(π, s)_K →ₗ[ℂ] I(π, t)_K`, the map `f ↦ h_{t - s} f`.
- `FlatWeight.correction χ hχ hχmem l X`, an endomorphism of `I(π, 0)_K` for a block index `l`
  and a matrix `X`: with `e_l` the `l`-th unit parameter (`Pi.single l 1`) and `R_s(X)` the right
  derivative on `I(π, s)_K` (`inducedLie π s (1 ⊗ₜ X)`),
  `Q_l(X) = shift e_l 0 ∘ R_{e_l}(X) ∘ shift 0 e_l - R_0(X)`.

## Main results

- `rightDerivative_finsetSum`: the right derivative of a finite sum of smooth functions is the
  sum of the right derivatives.
- `FlatWeight.smooth_ofReal_L`, `FlatWeight.smooth_logSum`: the functions `L_l` and
  `∑_l t_l L_l` are smooth as complex-valued functions.
- `FlatWeight.rightDerivative_logSum`: `R(X)(∑_l t_l L_l) = ∑_l t_l R(X) L_l`.
- `FlatWeight.hasMFDerivAt_translate`: for smooth `u`, the left translate `y ↦ u(g y)` has its
  manifold derivative at `1`.
- `FlatWeight.rightDerivative_flat`: for smooth `f`,
  `R(X)(h_t f)(g) = h_t(g) (R(X) f(g) + (∑_l t_l R(X) L_l(g)) f(g))`.
- `eq_of_kRestriction_eq χ hχ`, `kRestriction_injective χ hχ s`: a function of `I(π, s)_K` is
  determined by its restriction to `K`.
- `FlatWeight.kRestriction_shift`: `shift s t` does not change the restriction to `K`.
- `FlatWeight.compactRestriction_shift`: `shift s t` does not change compact pictures
  (`compactRestriction` of the module `Archimedean.Basic`).
- `FlatWeight.shift_shift`, `FlatWeight.shift_self`: `shift t r ∘ shift s t = shift s r` and
  `shift s s = id`. In particular each `shift s t` is a linear bijection.
- `FlatWeight.shift_inducedRep`: `shift s t` commutes with the right translations by `K`.
- `FlatWeight.kRestriction_inducedLie_shift`: on `K`,
  `R_t(X)(shift s t f) = R_s(X) f + (∑_l (t - s)_l R(X) L_l) f`.
- `FlatWeight.kRestriction_correction`: on `K`, `Q_l(X) f = R(X) L_l · f`.
- `FlatWeight.shift_inducedLie_shift`:
  `shift t 0 (R_t(X) (shift 0 t f)) = R_0(X) f + ∑_l t_l Q_l(X) f`. Transported to the fixed
  space `I(π, 0)_K`, the right derivative on `I(π, t)_K` is an affine function of `t`.

## Proofs

- `rightDerivative_finsetSum` is an induction on the finite set, using `rightDerivative_add` and
  smoothness of finite sums (`contMDiff_finsetSum`).
- `rightDerivative_flat` applies the chain rule to `exp ∘ (y ↦ ∑_l t_l L_l(g y))`
  (`HasMFDerivAt.comp` with the complex derivative of `Complex.exp`) and the product rule
  (`HasMFDerivAt.mul`) to `h_t f = (exp ∘ ∑_l t_l L_l) · f` at the point `1` of the left
  translates by `g`. The result is rearranged with `rightDerivative_logSum`.
- `eq_of_kRestriction_eq` writes `g = u m k` (`exists_unipotent_mul_levi_mul_compact` of the
  module `Archimedean.UnipotentLeviCompact`). Left `U`-invariance (the empty-word case of the
  invariance condition of `inducedKFinite`) and `inducedKFinite_character_covariance` of the
  module `Archimedean.CharacterBlockInduction` give
  `f(u m k) = characterInducingMultiplier χ s m · f(k)` for every `f` in `I(π, s)_K`, so two
  functions with the same restriction to `K` agree.
- `shift` is well defined by `flat_mem_inducedKFinite`; linearity is pointwise.
  `kRestriction_shift` holds because `h_{t - s} = 1` on `K` (`FlatWeight.apply_compact`).
  For `compactRestriction_shift`, at `m ∈ M` and `k ∈ K` the factor
  `h_{t - s}(m k) = ∏_i |det m_i|_F^{(t - s)_i}` (`FlatWeight.apply_mul_left_levi`) cancels the
  quotient of the inducing characters of `I(π, t)` and `I(π, s)`
  (`FlatSection.inducingCharacter_add`).
  `shift_shift`, `shift_self` and `shift_inducedRep` follow from `eq_of_kRestriction_eq`; for the
  last one, `K` is closed under products.
- `kRestriction_inducedLie_shift` unfolds the right derivative on `I(π, t)_K`
  (`kFiniteLie_one_tmul_apply_coe`), applies `rightDerivative_flat` and evaluates `h_{t - s}` at
  points of `K`.
- `kRestriction_correction` combines `kRestriction_shift` and `kRestriction_inducedLie_shift`
  with `t - s = e_l`. `shift_inducedLie_shift` compares restrictions to `K` with the same two
  results and `kRestriction_correction`, and concludes by `eq_of_kRestriction_eq`.
