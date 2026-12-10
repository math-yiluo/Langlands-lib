# Twisted orbital integrals vanish on twisted commutators

Module `Langlands.Representation.RealReductive.TwistedOrbitalCommutatorStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`TwistedOrbitalCommutatorStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G`, and does not prove it. It is the entry S11.0a of the design
note `notes/representation/real-reductive-groups-design.md`, used in step (1) of its item
S11.1: there the multiplied Lefschetz measure is a sum of terms `a * ψ − ψ * θ_*(a)`, on
which the statement says the twisted orbital integrals vanish.

## Statement

Let `θ : R.SmoothKAutomorphism` (a group automorphism of `G`, smooth in both directions for
the exponential charts, with `θ(K) = K`) and `δ ∈ G`, and assume that the twisted class
`Langlands.TraceFormula.twistedClass ⊤ θ δ = {x⁻¹ δ θ(x) | x ∈ G}` is closed. Let
`I_δ = twistedCentralizer θ δ = {x | x⁻¹ δ θ(x) = δ}`, give the left coset space
`I_δ \ G` (`LeftQuotient`, with the quotient topology) its Borel σ-algebra, and let `ν` be a
measure on it that is finite on compact sets (`IsFiniteMeasureOnCompacts`) and invariant
under every right translation `I_δ x ↦ I_δ x g` (`rightTranslate`, `MeasurePreserving`).
Then for every `a ∈ R(𝔤, K)` (`R.kFiniteDistributionAlgebra`) and every test function
`ψ ∈ R.smoothTestFunctions`,

`twistedOrbitalIntegral θ δ ν (a * ψ − ψ * θ_*(a)) = 0`,

that is, `∫_{I_δ \ G} (a * ψ − ψ * θ_*(a))(x⁻¹ δ θ(x)) dν(x) = 0`, with
`a * ψ = R.leftConvolution a ψ`, `ψ * a = R.rightConvolution ψ a` and
`θ_* = θ.distributionTransport`.

The automorphism is any smooth automorphism preserving `K`; the design note uses the case
`θ = 1` and the case `θ(g) = s(g)⁻¹` of `LefschetzFunctionStatement`.

## Why it holds

The conventions of `KFiniteDistributionAlgebra` give, for the Dirac measure `a = δ_y`,
`(a * ψ)(z) = ψ(y⁻¹ z)`, `θ_* δ_y = δ_{θ(y)}` and `(ψ * θ_* a)(z) = ψ(z θ(y)⁻¹)`. With
`φ = ψ(· θ(y)⁻¹)`, `ψ(y⁻¹ z) = φ(y⁻¹ z θ(y))`, and the substitution `x ↦ x y` (allowed as
`ν` is right invariant) gives `∫ φ(y⁻¹ x⁻¹ δ θ(x) θ(y)) dν(x) = ∫ φ(x⁻¹ δ θ(x)) dν(x)`. For a
general `a`, supported on `K`, the same computation is done under the pairing with `a`: as
the class is closed, the orbit map `I_δ \ G → G` is a homeomorphism onto it, so the integrand
`x ↦ f(x⁻¹ δ θ(x))` of a test function `f` has compact support, uniformly for `y` in a
compact set, and the derivatives in `y` that `a` takes pass under the integral.

## Examples

- `G = ℝ^×`, `θ = 1`. The class of `δ` is `{δ}`, `I_δ = G`, `I_δ \ G` is a point and `ν` is
  `c` times its Dirac measure; the statement says `c (a * ψ − ψ * a)(δ) = 0`, which holds as
  the convolution on the abelian group `G` is commutative.
- `G = ℝ^×`, `θ(x) = x⁻¹`. The twisted class of `δ` is `{x⁻¹ δ x⁻¹} = δ ℝ_{>0}`, closed;
  `I_δ = {±1}`; `x ↦ t = x⁻²` identifies `{±1} \ ℝ^×` with `ℝ_{>0}`, where the right
  translations act by multiplication, so the measures `ν` are the multiples of `dt / t` and the
  twisted orbital integral is `c ∫_0^∞ f(δ t) dt / t`. For the derivative `a = X` at `1`
  (`⟨X, f⟩ = d/ds f(e^s)|_{s=0}`), `θ_* X = −X`, `(a * ψ)(z) = −z ψ'(z)` and
  `(ψ * θ_* a)(z) = z ψ'(z)`, so the integral is `−2c ∫_0^∞ δ ψ'(δ t) dt = 0`, as `ψ` vanishes
  near `0` and `∞`.

## Sources

No printed source is followed. The statement is derived in the design note (items S11.0a
and S11.1, step (1)), and the argument is the change of variables above.
