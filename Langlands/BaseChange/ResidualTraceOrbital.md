# Orbital integrals of the residual trace test function

The module `Langlands.BaseChange.ResidualTraceOrbital` (namespace
`Langlands.BaseChange.ResidualTrace`) computes the `κ`-orbital integrals of the function
`testFunction γ₀ ϖ χ` of `Langlands.BaseChange.ResidualTraceTest` at the points of the residual
neighbourhood `residualNbhd γ₀`. Throughout, `γ₀` is an integral `n × n` matrix (`n = m + 1`)
whose reduction has an irreducible characteristic polynomial over the residue field.

The argument is a variant of the sketch in the Markdown page of
`Langlands.BaseChange.KappaUnramifiedCuspidalTestStatement` and of Henniart's unramified
calculation (Ann. of Math. 123, 1986, 5.20). There, an element `D` whose reduction generates the
residue field of the unramified extension of degree `n` has the property that every `x` with
`x D x⁻¹ ∈ F^× GL_n(𝒪)` lies in `F^× GL_n(𝒪)`. Here only the consequence for `det x` is needed.
It is proved by a direct matrix computation, `exists_det_eq_pow_mul`, in place of the lattice
argument. The positivity of ordinary orbital integrals of nonnegative functions then gives the
nonvanishing.

## Results

The lattice lemma holds over any field with a valuation. All other results assume that `F` is a
nonarchimedean local field.

- `exists_det_eq_pow_mul` (lattice lemma): if `γ` and `x⁻¹ γ x` both lie in `residualNbhd γ₀`,
  then `det x = z ^ n · d` for some `z, d ∈ F^×` with `v(d) = 1`.
- `kappa_det_eq_one`: under the same hypotheses, `κ (det x) = 1` for every character
  `κ : Fˣ →* Circle` that is unramified (trivial where `residueNormalizedAbsoluteValue` is `1`)
  and satisfies `κ ^ n = 1`.
- `kappa_det_centralizer`: for such `κ` and `γ ∈ residualNbhd γ₀`, `κ ∘ det` is trivial on
  `glCentralizer γ`. Take `x = c` in the centralizer, so that `x⁻¹ γ x = γ`.
- `isRegularElliptic_of_mem` (characteristic zero): every `γ ∈ residualNbhd γ₀` is regular
  elliptic. `γ` is integral with reduction `reduce γ₀`, so its characteristic polynomial is
  irreducible over `F` (`irreducible_charpoly_of_reduce`). In characteristic zero an irreducible
  polynomial is separable.
- `indicatorTest`: for `(reduce γ₀).det ≠ 0`, the indicator function of `residualNbhd γ₀`, which
  is `testFunction γ₀ ϖ 1`, as a `SchwartzBruhat` function. `testFunction_one_of_mem` (no
  hypothesis on `γ₀`): `testFunction γ₀ ϖ 1` is `1` on the neighbourhood.
- `kappaOrbitalIntegral_testFunction_ne_zero`: let `F` be a nonarchimedean local field of
  characteristic zero, `κ` as above, `χ` any additive character of the residue field,
  `(reduce γ₀).det ≠ 0` and `γ ∈ residualNbhd γ₀`. Then
  `kappaOrbitalIntegral κ γ νγ (testFunction γ₀ ϖ χ) ≠ 0` for every Haar measure `μ` on
  `GL_n(F)`, every right-invariant Haar measure `μγ` on `glCentralizer γ` and every quotient
  measure `νγ` compatible with them (`QuotientIntegration.IsCompatible`).

## Proofs

**Lattice lemma.** Let `z` be an entry of `x` of maximal valuation; it is nonzero since `x` is
invertible. Then `G = z⁻¹ x` is integral and its reduction is nonzero, because one entry of `G`
is `1`. From `γ x = x (x⁻¹ γ x)` we get `γ G = G (x⁻¹ γ x)`. Both `γ` and `x⁻¹ γ x` are integral
with reduction `reduce γ₀`, so reducing gives `reduce γ₀ · reduce G = reduce G · reduce γ₀`.
Since `(reduce γ₀).charpoly` is irreducible, `IrreducibleCharpoly.det_ne_zero_of_mul_eq_mul`
shows that `reduce G` is invertible. Then `valuation_det_eq_one` gives `v(det G) = 1`. Finally
`det x = det (z G) = z ^ n det G`.

**`κ (det x) = 1`.** `κ(z)^n = κ^n(z) = 1`, and `κ(d) = 1` because `d` has normalized absolute
value `1` (`Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq`).

**Orbital nonvanishing.** By `kappa_det_centralizer`, `kappaOrbitalIntegral` is the integral over
`glCentralizer γ \ GL_n(F)` of `κ(det x) f(x⁻¹ γ x)`, where `f = testFunction γ₀ ϖ χ`. Write `f₀`
for `indicatorTest`. For each `x` the proof shows
`κ(det x) f(x⁻¹ γ x) = f(γ) · f₀(x⁻¹ γ x)`. If `x⁻¹ γ x` lies in the neighbourhood, then
`κ(det x) = 1` by `kappa_det_eq_one`. Moreover `x⁻¹ γ x` has the same trace as `γ`, so
`f(x⁻¹ γ x) = f(γ)` by `testFunction_eq_of_trace_eq`. Otherwise both sides vanish. Hence the
`κ`-orbital integral equals `f(γ)` times the ordinary orbital integral of `f₀` at `γ`. The value
`f(γ)` is a character value, hence nonzero. The function `f₀` is nonnegative with `f₀(γ) = 1`,
and `γ` is regular semisimple, so the orbital integral of `f₀` is positive by
`orbitalIntegralPositivity` (module `Langlands.BaseChange.OrbitalIntegralPositivity`).
