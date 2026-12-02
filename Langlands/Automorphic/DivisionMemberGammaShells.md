# Zeta integrals on a local division algebra as sums over shells

Module `Langlands.Automorphic.DivisionMemberGammaShells`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

Let `K` be a nonarchimedean local field, `D` a central division algebra over `K` of reduced
degree `n = CentralSimple.reducedDegree K D`, with the module topology and its Borel σ-algebra.
The Godement–Jacquet zeta integrals of `Langlands.Automorphic.DivisionMemberGammaFactor` weight the
integrand by `|ν(x)|^w = reducedNormPower absF n x w = |N_{D/K}(x)|^(w/n)`. The module shows that
for functions supported on finitely many shells `shell K D m` (module
`Langlands.Algebra.LocalDivisionLattices`) these integrals are Laurent polynomials in `q^(-s)`.

## The weight

* `IsNormalizedAbs q absF`: the hypothesis `absF a = q ^ log v_K(a)` for `a ≠ 0`, where `v_K` is the
  valuation of `K` with values in `ℤᵐ⁰`; the normalized absolute value of a completion of a number
  field satisfies it (`isNormalizedAbs_topologicalData`, module
  `Langlands.Automorphic.DivisionMemberGammaDivisionLevel`).
* `det_mulLeft_eq_norm`: `det(x ·) = N_{D/K}(x)`.
* `absF_det_mulLeft`: for `x ≠ 0`, `absF(det(x ·)) = q^(-n ordD x)`, from
  `localReducedNormIntValuation_pow`.
* `reducedNormPower_eq`: for `x ≠ 0`, `|ν(x)|^w = q^(-ordD(x) w)` (complex powers of the positive
  real `q`); `reducedNormPower_add_eq`: `|ν(x)|^(s + c) = q^(-ordD(x) c) (q^(-s))^ordD(x)` with
  `q^(-s) = spectralPoint q s`.

## Shell expansions

* `integral_shell_expansion`: if `g` is integrable and `g x ≠ 0` implies `x ≠ 0` and
  `ordD x ∈ I` for a finite set `I`, then `x ↦ g(x) X^{ordD x}` is integrable and
  `∫ g(x) X^{ordD x} dμ = ∑_{m ∈ I} (∫_{shell m} g) X^m`, by writing `g` as the sum of its
  restrictions to the shells.
* `shellLaurent μ h I = ∑_{m ∈ I} (∫_{shell m} h) T^m`, and `laurentEval_shellLaurent`.
* `shellWeight q Φ f (x) = Φ(x) f(x) q^(-ordD(x) ((n - 1)/2 - n))`.
* `hasShiftedSimpleZetaValue_of_shells`: if `shellWeight q Φ f` is integrable and `Φ f` is
  supported on the shells of `I`, then `HasShiftedSimpleZetaValue q absF n μ Φ f R` holds with
  `R = laurentToRatFunc (shellLaurent μ (shellWeight q Φ f) I)`: the shifted integrals converge for
  every `s` and equal `R` at `q^(-s)`, where the denominator of `R` does not vanish
  (`laurentToRatFunc_regular_and_eval`).

## Sources

The zeta integrals `Z(Φ, s, f) = ∫ Φ(x) f(x) |ν(x)|^s d^×x` are those of R. Godement, H. Jacquet,
*Zeta Functions of Simple Algebras*, LNM 260, 1972, §3, printed pp. 29–31 (retained source
`godement-jacquet-1972-zeta-simple-algebras`). The decomposition over shells is internal.
