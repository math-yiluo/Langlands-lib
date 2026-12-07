# Exponent weights, right derivatives and changes of exponents

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ExponentWeightCalculus`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N` and blocks `π`. Write
`K = unitaryCompact F N`, `I(π, s)_K = inducedKFinite π s` for the `K`-finite vectors of the
normalized parabolic induction of Mœglin–Waldspurger (§I.1), `R(X)` for the right derivative
in the direction of a real matrix `X` (`rightDerivative`; on `I(π, s)_K` it is
`inducedLie π s (1 ⊗ₜ X)`), and `w_d = exponentWeight B d` for the smooth weight of the
module `Archimedean.CompactWeights`, which transforms on the left under the parabolic subgroup
by `∏_l |det m_l|^{d_l}` and is identically one on `K`. Multiplication by `w_{t - s}` is the
map `changeExponents B π s t : I(π, s)_K → I(π, t)_K`; it does not change compact pictures
(`compactRestriction_changeExponents`).

The module computes the right derivatives of the exponent weights and how `R(X)` interacts
with `changeExponents`. The module `Archimedean.ShiftInvariance` uses these lemmas to compare
intertwining integrals at shifted exponents.

## Definitions

- `blockLog B l g`: the real logarithm of `w_{e_l}(g)`, as a complex number, where `e_l` is
  the `l`-th coordinate vector (`Pi.single l 1`). Thus `w_d = exp (∑_l d_l · blockLog B l)`.
- `unitaryToCompact q`: a unitary matrix `q` as an element of `K`.
- `exponentCorrection π s l X : I(π, s)_K →ₗ[ℂ] I(π, s)_K`: the map
  `f ↦ changeExponents (s + e_l) s (R(X) (changeExponents s (s + e_l) f)) - R(X) f`. By
  `exponentCorrection_coe` it is multiplication by the function `R(X)(blockLog B l)`; the
  definition realizes this multiplication as an endomorphism of `I(π, s)_K`.


## Main results

Exponent weights and right derivatives:

- `exists_exponentWeight_single_eq`, `exponentWeight_single_re_pos`: `w_{e_l}(g)` is
  `exp r` for a real `r`, so its real part is positive.
- `exponentWeight_eq_exp`: `w_d(g) = exp (∑_l blockLog B l g · d_l)`.
- `exponentWeight_add`, `exponentWeight_zero`: `w_{d + d'} = w_d w_{d'}` and `w_0 = 1`.
- `contMDiff_blockLog`: `blockLog B l` is smooth on `GL_N(F)`.
- `rightDerivative_mul_functions`: the Leibniz rule
  `R(X)(w f) = R(X)(w) f + w R(X)(f)` for smooth `w`, `f`.
- `rightDerivative_exp_comp`: the chain rule `R(X)(exp ∘ L) = (exp ∘ L) · R(X)(L)` for smooth
  `L`.
- `rightDerivative_sum_of_contMDiff`: `R(X)` is additive over finite sums of smooth functions.
- `rightDerivative_exponentWeight`:
  `R(X)(w_d)(g) = w_d(g) · ∑_l d_l R(X)(blockLog B l)(g)`.

Changing exponents:

- `changeExponents_coe`: the underlying function of `changeExponents B π s t f` is `w_{t-s} f`.
- `inducedLie_one_tmul_coe`: the underlying function of `inducedLie π s (1 ⊗ₜ X) f` is
  `R(X) f`.
- `changeExponents_changeExponents`, `changeExponents_self`: changing from `s` to `t` and then
  from `t` to `u` is changing from `s` to `u`, and changing from `s` to `s` is the identity.
- `changeExponents_inducedRep`: `changeExponents` commutes with the action of `K` by right
  translation.
- `compactRestriction_inducedRep'`: the compact picture of the right translate of `f` by a
  unitary matrix `q` at `k` is the compact picture of `f` at `k q`.
- `exponentCorrection_coe`: the underlying function of `exponentCorrection π s l X f` is
  `R(X)(blockLog B l) · f`.
- `inducedLie_changeExponents`: the right derivative after a change of exponents,
  `R(X) (changeExponents s t f) =
  changeExponents s t (R(X) f + ∑_l (t_l - s_l) • exponentCorrection π s l X f)`, that is,
  `R(X)(w_{t-s} f) = w_{t-s} (R(X) f + ∑_l (t_l - s_l) R(X)(blockLog B l) f)`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1: the normalized induced representations `I(π, s)`, whose exponents `s` the map
  `changeExponents` changes.
- The lemmas are internal to the Library: they are the Leibniz and chain rules for right
  derivatives applied to the weights `exponentWeight`. The formula
  `inducedLie_changeExponents` makes the dependence of the right derivatives on the exponent
  affine.
