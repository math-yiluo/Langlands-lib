# Exponentials of derivations of a complex Lie algebra

Module `Langlands.Representation.RealReductive.AdjointEndExp`, namespace
`Langlands.RealReductive.AdjointEnd`.

Let `L` be a finite-dimensional complex Lie algebra that is also a real vector space with
compatible scalars, and give `Module.End ℂ L` the normed structures of
[AdjointEndNormed](AdjointEndNormed.md). Write `exp` for `NormedSpace.exp` and `ad` for
`LieAlgebra.ad ℂ L`.

## Statements

- `expAd_eq`: `expAd L X = exp (ad X)`. It holds by `rfl`, because the topology of `normedRing L`
  is the module topology used in the definition of `expAd`.
- `adEval L a : Module.End ℂ L →L[ℝ] Module.End ℂ L`, `T ↦ ad (T a)` (`adEval_apply`).
- `exp_mul_ad` (**the exponential of a derivation is an automorphism**): if
  `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆` for all `x`, `y`, then `exp D * ad a = ad (exp D a) * exp D`,
  that is, `exp D ⁅a, x⁆ = ⁅exp D a, exp D x⁆`.
- `exp_mul_eq_of_mul_eq_zero`: if `D * R = 0`, then `exp D * R = R`.
- `mul_ad_of_forall_exp`: if `exp (t D) * ad a = ad (exp (t D) a) * exp (t D)` for every real
  `t`, then `D * ad a = ad (D a) + ad a * D`.
- `mul_eq_zero_of_forall_exp`: if `exp (t D) * R = R` for every real `t`, then `D * R = 0`.
- `mul_comm_of_forall_exp`: if `exp (t D)` commutes with `C` for every real `t`, then so does `D`.

## Proofs

`exp_mul_ad`: the function `g t = exp (-t D) * ad (exp (t D) a) * exp (t D)` of a real variable
has derivative
`exp (-t D) * (-D * ad v + ad (exp (t D) (D a)) + ad v * D) * exp (t D)`, `v = exp (t D) a`
(`hasDerivAt_exp_smul_const` and the chain rule for the continuous linear map `adEval L a`).
Since `D` commutes with `exp (t D)` and is a derivation, `D * ad v = ad (D v) + ad v * D` and
`ad (exp (t D) (D a)) = ad (D v)`, so the derivative is `0`. Hence `g 1 = g 0 = ad a`
(`is_const_of_deriv_eq_zero`), and multiplying by `exp D` on the left gives the claim.
`exp_mul_eq_of_mul_eq_zero` is the same argument for `t ↦ exp (t D) * R`, whose derivative is
`exp (t D) * D * R = 0`.

The three converse statements differentiate both sides of the identity at `t = 0`
(`HasDerivAt.unique`), using `exp (0 • D) = 1` and the derivative `D` of `t ↦ exp (t D)` at `0`.

The exponential of a nilpotent derivation is an automorphism by the Leibniz formula (Humphreys,
*Introduction to Lie Algebras and Representation Theory*, GTM 9, Springer, 1972, §2.3, printed
p. 9); `exp_mul_ad` is the general statement for the convergent exponential series, proved by
differentiation instead.
