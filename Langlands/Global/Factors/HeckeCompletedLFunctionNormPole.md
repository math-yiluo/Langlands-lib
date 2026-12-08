# The pole at 0 of the completed L-function of the idele norm

Let \(K\) be a number field and \(\chi\) the Hecke character given by the idele
norm, \(\chi(x) = \|x\|\). In Lean this is the hypothesis

```
hχ : ∀ x : Ideles K,
  ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)
```

At a finite place \(v\), \(\chi_v(\varpi_v) = N(v)^{-1}\), so the finite Euler
product of \(\chi\) is \(\prod_v (1 - N(v)^{-1-s})^{-1} = \zeta_K(s+1)\).
Classically \(\zeta_K\) has a simple pole at \(s = 1\) (Neukirch, *Algebraic
Number Theory*, Chapter VII, §5). So a completed L-function \(\Lambda\) of
\(\chi\) (`HeckeCharacter.IsCompletedLFunction χ Λ`) has a pole at \(s = 0\).
This module proves the consequence for reciprocals that is used when
\(1/\Lambda\) is evaluated at \(0\). The module
`Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal` shows that
\(1/\Lambda\) agrees near \(0\) with a holomorphic function
(`HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq_of_eq_norm`).
The present module shows that this holomorphic function vanishes at \(0\).

As in `HeckeCompletedLFunctionReciprocal`, \(\Lambda\) is constrained only as a
meromorphic function. Its values at poles are arbitrary, so \(1/\Lambda\) is
compared with other functions only at points where \(\Lambda\) is holomorphic.

## The Euler coefficients of the idele norm

The declarations in this section live in the namespace `HeckeEulerProduct` and
take `hχ` as a hypothesis.

- `isUnramifiedAt_of_eq_norm`: \(\chi\) is unramified at every finite place
  \(v\). A unit \(a\) of the local integers has \(\|a\| \le 1\) and
  \(\|a^{-1}\| \le 1\), hence \(\|a\| = 1\), and \(\chi_v(a) = \|a\| = 1\).
- `coeff_ofReal_of_eq_norm`: for real \(t\), the coefficient
  `coeff χ v t` of the reciprocal Euler product is
  \(N(v)^{-(1+t)}\), a real number. Its conductor exponent is \(0\)
  (`HeckeFunctionalEquation.multiplicativeConductor_eq_zero_of_isUnramifiedAt`),
  \(\chi_v(\varpi_v) = N(v)^{-1}\) (`norm_uniformizerUnit`), and the spectral
  variable at \(t\) is \(N(v)^{-t}\) (`residueCardinality_eq`).

## The reciprocal Euler product tends to 0

Let \(Q(s) = \prod_v (1 - a_v(s))\) be `HeckeEulerProduct.inverseEulerProduct χ s`.

- `norm_inverseEulerProduct_le_of_eq_norm`: for real \(t > 0\),
  \[
    |Q(t)| \le \exp\Bigl(-\sum_v N(v)^{-(1+t)}\Bigr).
  \]
  Each factor \(1 - N(v)^{-(1+t)}\) lies in \([0, 1]\) and is at most
  \(\exp(-N(v)^{-(1+t)})\) (`Real.add_one_le_exp`). The finite partial products
  converge to \(Q(t)\) (`hasProd_one_sub_coeff` with exponent \(\beta = 1\),
  obtained from `norm_finiteComponent_uniformizer_of_norm_onIdeles`). The
  partial sums of the exponent converge to the full sum
  (`summable_absNorm_rpow`). The bound passes to the limit
  (`le_of_tendsto_of_tendsto'`).
- `tendsto_inverseEulerProduct_of_eq_norm`: \(Q(t) \to 0\) as \(t \to 0^+\).
  The prime sum satisfies
  \[
    \sum_v N(v)^{-s} + \log(s - 1) = O(1) \qquad (s \to 1^+)
  \]
  (`FrobeniusDensity.primeSum_toReal_add_log_isBigO`, with the sum written as
  a real series by `NumberField.PrimeNormSum.primeSum_toReal`). So there is a
  constant \(C\) with \(\sum_v N(v)^{-(1+t)} \ge -\log t - C\) for small
  \(t > 0\). Hence \(|Q(t)| \le e^{C} t\), which tends to \(0\)
  (`squeeze_zero_norm'`).

## The pole

- `HeckeCharacter.IsCompletedLFunction.eq_zero_of_eq_inv_of_eq_norm`: let
  \(\Lambda\) be a completed L-function of the idele norm, and let
  \(c : \mathbb C \to \mathbb C\) be continuous at \(0\) with
  \(c(s) = \Lambda(s)^{-1}\) for all \(s\) near \(0\) at which \(\Lambda\) is
  holomorphic. Then \(c(0) = 0\).

  Proof. `HeckeCharacter.IsCompletedLFunction.exists_mul_mul_eq_one` gives an
  entire \(D\) with \(\Lambda(s)D(s)Q(s) = 1\) wherever
  \(1 < 1 + \operatorname{Re} s\) and \(\Lambda\) is holomorphic at \(s\). Since
  \(\Lambda\) is meromorphic at \(0\), it is holomorphic at all real \(t > 0\)
  close to \(0\). At those points \(c(t) = \Lambda(t)^{-1} = D(t)Q(t)\). As
  \(t \to 0^+\) the right side tends to \(D(0) \cdot 0 = 0\), and the left side
  tends to \(c(0)\) by continuity. Limits are unique, so \(c(0) = 0\).

Applied to the holomorphic function of
`HeckeCharacter.IsCompletedLFunction.exists_analyticAt_inv_eq_of_eq_norm`, this
says that the analytic continuation of \(1/\Lambda\) vanishes at \(0\).

## The statement

`HeckeCompletedLFunctionNormPole K` is the proposition of the last theorem,
quantified over all Hecke characters \(\chi\) of \(K\) equal to the idele norm,
all completed L-functions \(\Lambda\) of \(\chi\), and all such \(c\):

```
∀ (χ : HeckeCharacter K) (Λ : ℂ → ℂ), χ.IsCompletedLFunction Λ →
  (∀ x : Ideles K,
    ((χ.onIdeles x : ℂˣ) : ℂ) = (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
  ∀ c : ℂ → ℂ, ContinuousAt c 0 → (∀ᶠ s in 𝓝 0, AnalyticAt ℂ Λ s → c s = (Λ s)⁻¹) →
    c 0 = 0
```

`heckeCompletedLFunctionNormPole` proves it for every number field \(K\) by
`HeckeCharacter.IsCompletedLFunction.eq_zero_of_eq_inv_of_eq_norm`.
