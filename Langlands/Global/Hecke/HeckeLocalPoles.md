# Local behaviour of a completed Hecke L-function away from the dual pole

Module `Langlands.Global.Hecke.HeckeLocalPoles`, namespace `Langlands.Global.HeckePoles`.

Let `χ` be a Hecke character of a number field `K` (`HeckeCharacter K`), with archimedean
components presented by real data `dR` and complex data `dC` (hypotheses `hR`, `hC`). Write
`n = finrank ℝ (mixedSpace K) = [K : ℚ]` and `e = scalingExponent dR dC` for the total exponent
of the presentations (module `Langlands.Global.Hecke.HeckeResidue`). Let `Λ : ℂ → ℂ` be
meromorphic on `ℂ` such that, for `Re s > σ₀`, the Euler product of the finite local factors
`lFactor (topologicalData v) (χ.finiteComponent v) s` converges (`HasProd`) to `Λ(s)` times the
product of the denominators of the archimedean local factors of `dR` and `dC`. These are the
data in `HeckeCharacter.IsCompletedLFunction`.

The main result `exists_sub_mul_eventuallyEq` describes the germ of `Λ` at every `s₀` with
`e + n (s₀ - 1) ≠ 0`: there is a function `h` holomorphic at `s₀` with
`(s - s₀) Λ(s) = h(s)` for all `s ≠ s₀` near `s₀`, and `h(s₀) ≠ 0` exactly when `χ ‖·‖^{s₀}` is
the trivial character of the ideles. The excluded points `e + n (s₀ - 1) = 0` are those where
`χ ‖·‖^{s₀}` can be the idele norm.

The module also proves two facts about germs that turn such an `h` into the two conclusions of
`HeckeCompletedLFunctionPolesStatement`, and an identity theorem for functions meromorphic on `ℂ`
that agree on a right half-plane.

## Provenance

Internal. It is the half of Hecke's theorem on the poles of the completed L-function
(E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen
II*, Math. Z. 6 (1920); J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*,
1950, Main Theorem 4.4.1, printed in Cassels–Fröhlich, *Algebraic Number Theory*, 1967) that
concerns the possible pole coming from the primal constant term of the theta series. The
analysis follows the Library's construction of the Mellin transform through class theta series,
used in the proof `heckeGlobalFunctionalEquation_proof` of the global functional equation.

## Main results

Germs:

- `eventually_sub_mul_eq_of_ne_zero`: if `h` is holomorphic at `s₀`,
  `(s - s₀) Λ(s) = h(s)` for `s ≠ s₀` near `s₀`, and `h(s₀) ≠ 0`, then
  `(s - s₀) Λ(s) = h(s)` near `s₀` at every `s` where `Λ` is holomorphic.
- `exists_eventually_eq_of_eq_zero`: under the same hypotheses with `h(s₀) = 0`, there is a
  function `c` holomorphic at `s₀` with `Λ(s) = c(s)` near `s₀` at every `s` where `Λ` is
  holomorphic.
- `eventuallyEq_nhdsNE_of_eq_of_lt_re`: two functions meromorphic on `ℂ` that agree on a right
  half-plane `Re s > σ` agree on a punctured neighbourhood of every point.

Theta data:

- `exists_thetaData_constant`: the theta data of a finite divisor `d` given by
  `HeckeAssembly.exists_thetaData` (weight `mixedChar dR dC`, scaling constant `l`,
  functions `f`, `g` built from the theta series), together with the value
  `A = thetaCoeff χ d 0 · gaussF aR aC dR dC 0` of their constant term.
- `exists_sub_mul_Itilde`: for theta data `T` on a dyadic cone in a space of dimension `n`,
  whose weight satisfies `T.χ (r • x) = exp(log r · e) · T.χ x` for `r > 0` and with
  `T.l = exp(log 2 · e)`, there is a function `k` holomorphic at `s₀` with
  `(s - s₀) T.Itilde s = k(s)` for `s ≠ s₀` near `s₀`, and `k(s₀) = T.J s₀ / (n log 2)` if
  `e + n s₀ = 0`, `k(s₀) = 0` otherwise.

The germ:

- `exists_sub_mul_eventuallyEq`: for `Λ`, `σ₀`, `dR`, `dC` as above and `s₀` with
  `scalingExponent dR dC + n (s₀ - 1) ≠ 0`, there is `h` holomorphic at `s₀` with
  `(s - s₀) Λ(s) = h(s)` for `s ≠ s₀` near `s₀`, and `h(s₀) ≠ 0` if and only if
  `χ(x) ‖x‖^{s₀} = 1` for every idele `x`.

## Implemented proof

- `eventually_sub_mul_eq_of_ne_zero`: off `s₀` this is the hypothesis. At `s₀` itself `Λ` cannot
  be holomorphic: otherwise `(s - s₀) Λ(s)` would tend to `0` as `s → s₀`, while it tends to
  `h(s₀) ≠ 0`.
- `exists_eventually_eq_of_eq_zero`: take `c = dslope h s₀`, which is holomorphic at `s₀`
  (`HasFPowerSeriesAt.has_fpower_series_dslope_fslope`) and equals `h(s) / (s - s₀) = Λ(s)` for
  `s ≠ s₀`. If `Λ` is holomorphic at `s₀`, both `Λ` and `c` are continuous there and agree on a
  punctured neighbourhood, so `Λ(s₀) = c(s₀)`.
- `eventuallyEq_nhdsNE_of_eq_of_lt_re`: the difference `Λ₁ - Λ₂` is meromorphic on `ℂ` and has
  order `⊤` at a point of the half-plane. Since `ℂ` is connected, its order is `⊤` everywhere
  (`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`), that is, it vanishes on a
  punctured neighbourhood of every point.
- `exists_thetaData_constant`: the proof of `HeckeAssembly.exists_thetaData` repeated: the theta
  data are built by `Hecke.coneThetaData`, whose constant term is `A = a(0) F(0)` by definition,
  so the extra conjunct holds by `rfl`.
- `exists_sub_mul_Itilde`: if `e + n s₀ = 0` this is
  `DyadicCone.ThetaData.exists_analyticAt_sub_mul_eventuallyEq`. Otherwise
  `DyadicCone.ThetaData.exists_analyticAt_eventuallyEq` gives `g` holomorphic at `s₀` with
  `T.Itilde = g` off `s₀`, and `k(s) = (s - s₀) g(s)`.
- `exists_sub_mul_eventuallyEq`: take the standard additive character
  `standardGlobalAdditiveCharacter K` and the local data of `χ` and `χ⁻¹` (`localData`), with
  presentations `dR'`, `dC'` of `χ⁻¹`. As in `heckeGlobalFunctionalEquation_proof`, let
  `Λ'(s) = (∑_C classFactor χ (classRepresentative C) s · M_C(s)) / (w E(s))`, where `M_C` is
  the Mellin transform of the theta data `T_C` of the class `C` (`exists_thetaData_constant`),
  `w` is the number of roots of unity in `K`, and `E` is the entire nowhere-vanishing function
  of `exists_archimedeanZeta`; for `Re s` large, `E(s)` is the Gaussian archimedean zeta
  integral `∫ gaussF · χV · N^{s-1}` times the product `D(s)` of the denominators of the
  archimedean local factors. `Λ'` is meromorphic on `ℂ`. For `Re s` large,
  `sum_classFactor_mul_M` and `exists_archimedeanZeta` give `Λ'(s) · D(s) = finiteMellin χ s`,
  where `D` is the product of the archimedean denominators. The finite Euler product converges
  to both `finiteMellin χ s` (`exists_finiteMellin_common_halfPlane`) and `Λ(s) D(s)`, and
  `D(s) ≠ 0` there, so `Λ(s) = Λ'(s)`. By the identity theorem `Λ = Λ'` off `s₀` near `s₀`.

  The theta data have weight `mixedChar dR dC`, homogeneous of exponent `e` (`mixedChar_smul`),
  and scaling constant `T_C.l = mixedChar dR dC (2 • 1) = exp(log 2 · e)`. Their first-shell
  integrals `T_C.J` depend only on the weight, so they coincide for all classes. Write
  `M_C(s) = E₁(s) + E₂(s) + B_C Ĩ_C(s - 1) - A_C Ĩ_C(s)`. The functions `E₁`, `E₂` are entire;
  since `e + n (s₀ - 1) ≠ 0`, `Ĩ_C(s - 1)` agrees off `s₀` with a function holomorphic at `s₀`
  (`exists_analyticAt_eventuallyEq`, composed with `s ↦ s - 1`); and `exists_sub_mul_Itilde`
  handles `(s - s₀) Ĩ_C(s)`. Hence `(s - s₀) M_C(s)` agrees off `s₀` with a function `k_C`
  holomorphic at `s₀`, with `k_C(s₀) = -A_C · J(s₀) / (n log 2)` if `e + n s₀ = 0` and
  `k_C(s₀) = 0` otherwise. Put
  `h(s) = (∑_C classFactor χ (classRepresentative C) s · k_C(s)) / (w E(s))`.

  If `e + n s₀ ≠ 0`, then `h(s₀) = 0`, and `χ ‖·‖^{s₀}` is not trivial by
  `scalingExponent_add_eq_zero_of_trivial`. If `e + n s₀ = 0`, then, using
  `A_C = thetaCoeff χ (classRepresentative C) 0 · gaussF aR aC dR dC 0`,
  `h(s₀) = -R / (n log 2 · w E(s₀))` with
  `R = (∑_C classFactor χ (classRepresentative C) s₀ · thetaCoeff χ (classRepresentative C) 0) ·
  gaussF aR aC dR dC 0 · J(s₀)`, and `residue_ne_zero_iff` says that `R ≠ 0` exactly when
  `χ ‖·‖^{s₀}` is trivial.
