# The reduction of the invariant integral to the Levi factor

Module `Langlands.Representation.RealReductive.InvariantIntegralLeviReductionStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`InvariantIntegralLeviReductionStatement`, and proves nothing.

## Setting

`R : RealReductiveGroup 𝔸 G` is any linear real reductive group of the Library, with no
further hypothesis. The other data are:

- `𝔥`, a θ-stable Cartan subalgebra (`R.IsThetaStableCartan 𝔥`), with Cartan subgroup
  `H = R.cartanSubgroup 𝔥 ≤ ⁰G`, its ρ-covers `R.rhoCover 𝔥 Φ`, regular sets
  `R.rhoCoverRegularSet 𝔥 Φ` (`ξ_α(h) ≠ 1` for every `α ∈ Φ`, module
  `Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`) and invariant
  integral `F_f^H = R.invariantIntegral 𝔥 Φ ν f` (module
  `Langlands.Representation.RealReductive.InvariantIntegral`):
  `F_f^H(h, z) = ε_R(h) Δ(h, z) ∫_{H\⁰G} f(g⁻¹ h g) dν`, with
  `Δ(h, z) = z ∏_{α∈Φ} (1 − ξ_α(h)⁻¹)`.
- `P = MAN`, a parabolic pair whose split component `𝔞 = P.splitPart` is `𝔥 ∩ 𝔭` (the
  hypothesis `P.splitPart = (𝔥 ∩ 𝔭).map _`, as in the module
  `Langlands.Representation.RealReductive.CartanFullLeviCover`). Then `𝔥 = 𝔱 ⊕ 𝔞` with
  `𝔱 = 𝔥 ∩ 𝔨`, and `H` lies in `MA`.
- `Φ`, a positive system of the roots of `𝔥` adapted to `P`: every `α ∈ Φ` that is not
  imaginary has `Re α(H₀) > 0`, where `H₀ = P.regularElement` is viewed in `𝔥`. The roots of
  `(𝔥_ℂ, 𝔫_ℂ)` are then the nonimaginary elements of `Φ`. Such a `Φ` with any prescribed
  imaginary part exists (`exists_adapted_cartanPositiveSystem`, module
  `Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem`).
- `L = MA = P.leviGroup`, its Cartan subalgebra `B = P.leviCartan 𝔥` (the subalgebra `𝔥` seen
  in the Lie algebra of `L`; it is elliptic in `L` by `ParabolicPair.leviCartan_isElliptic`),
  the Cartan subgroup `T = L.cartanSubgroup B ≤ ⁰L = M`, and the positive system
  `S = P.fullLeviPositiveSystem Φ`, the images of the imaginary roots in `Φ` (module
  `Langlands.Representation.RealReductive.CartanFullLeviRoots`). `F^T = L.invariantIntegral B S νL`
  is the invariant integral of `L` on the ρ-cover `L.rhoCover B S`.
- Compatible measures `(μ, μH, ν)` for `H\⁰G` and `(μL, μT, νL)` for `T\⁰L`
  (`IsCompatible`) and a Haar measure `μN` of `N`.
- For `f : ⁰G → ℂ` and `Y ∈ 𝔞₀ = P.splitZeroPart = 𝔞 ∩ ⁰𝔤`, the function
  `u_Y(m) = P.constantTerm μN (R.conjugationAverage f) (m · exp Y)` on `⁰L`: the slice at
  `exp Y` of the constant term `(f̄)^P(m) = e^{−ρ(H(m))} ∫_N f̄(nm) dn` of the average
  `f̄(x) = ∫_K f(k x k⁻¹) dk` (module `Langlands.Representation.RealReductive.ConstantTerm`).

## Statement

`InvariantIntegralLeviReductionStatement` says that for all such data there is a real
`c > 0` fixed before the choice of the continuous test function `f : ⁰G → ℂ` and the regular
point `x = (h, z)` in the ρ-cover of `H`. Assume that
`centralizingOrbitFunction H h f` is integrable against `ν`. For every `t ∈ T` and `Y ∈ 𝔞₀`
with `t · exp Y = h`, the statement gives integrability of
`centralizingOrbitFunction T t u_Y` against `νL` and, for every `w ∈ ℂˣ` with `(t, w)` in
the ρ-cover of `T`, the identity

`F_f^H(h, z) = c · (z e^{−ρ(Y)} / w) · F^T_{u_Y}(t, w)`,

with `ρ = P.rho` the half-sum of the positive roots of `(P, A)` with multiplicities.

The hypothesis at `h` specifies the absolute convergence under which Wallach defines
the invariant integral in 7.4.8 (1), printed p. 249. Integrability of the Levi orbit
function is a consequence of the quotient calculation and the change of variables on `N`.

## The factor `ζ`

The factor `ζ = z e^{−ρ(Y)} / w` is the factor `ζ = z / (a^{ρ_P} z_M)` of the route of S14.3 in
the design note `notes/representation/real-reductive-groups-design.md`, with `a = exp Y` and
`z_M = w`. Since `z² = ξ_{2ρ_Φ}(h)`, `w² = ξ_{2ρ_S}(t)` and the imaginary roots vanish on
`𝔞`, `ζ² = ξ_{2ρ_Σ}(t) e^{2(ρ_Σ(Y) − ρ(Y))}`, where `ρ_Σ` is the half-sum of the
nonimaginary roots in `Φ`; on `𝔞` it equals `ρ`, so `ζ² = ξ_{2ρ_Σ}(t)`. The real roots
vanish on `𝔱`, and conjugate complex roots satisfy `ᾱ = −α` there, so `2ρ_Σ` vanishes on `𝔱`;
and `|ξ_{2ρ_Σ}(t)| = |det Ad(t)|_𝔫| = 1`. Thus `ζ` is locally constant of modulus one on the
fibre product of the two covers. Wallach's 7.4.10 (2) omits
this factor, which need not be `1` when `T` is disconnected; the design note gives an example
in `PGL(2, ℝ)`.

## Outline of the formula

This is the computation of Wallach 1988, 7.4.8 (2), Lemma 7.4.9 and 7.4.10, and Knapp 1986,
Lemma 10.17, recorded to explain the factors; the module does not prove it.

1. `⁰G = K N (MA ∩ ⁰G)`, `MA ∩ ⁰G = M A₀` and `H = T A₀`, so the quotient integral over
   `H\⁰G` becomes, up to a positive constant fixed by the measures, an integral over `K`,
   `N` and `T\M`. The integral over `K` produces `f̄`.
2. For `m' ∈ MA` with `Ad(m')` having no eigenvalue `1` on `𝔫`, the map
   `n ↦ n m' n⁻¹ m'⁻¹` of `N` has Jacobian `|det(1 − Ad(m'))|_𝔫|`, so
   `∫_N f̄(n m' n⁻¹) dn = |det(1 − Ad(m'))|_𝔫|⁻¹ ∫_N f̄(n m') dn`, and
   `∫_N f̄(n m') dn = e^{ρ(Y)} (f̄)^P(m')` for `m' ∈ M exp Y`.
3. `|det(1 − Ad h)|_𝔫| = e^{2ρ(Y)} |∏_{α∈Φ∖Φ_I} (1 − ξ_α(h)⁻¹)|`, with `Φ_I` the imaginary
   roots in `Φ`. The real roots of `Φ` all lie in `Φ ∖ Φ_I` and the complex ones there come in
   conjugate pairs `α, ᾱ` with `ξ_ᾱ = conj ξ_α`, so `ε_R(h) ∏_{α∈Φ∖Φ_I}(1 − ξ_α(h)⁻¹)` is
   positive. `L` has no real roots for `B`, so its sign `ε_L` is `1`, and `ξ_α(h) = ξ_α(t)`
   for imaginary `α`.

Together these give `F_f^H(h, z) = c ζ F^T_{u_Y}(t, w)`.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.4.8 (2), Lemma 7.4.9 and
  7.4.10 (1)–(2), printed pp. 248–250 (the reduction), 7.4.4 (1), printed p. 245 (the
  average over `K`), 7.2.1, printed p. 231 (the constant term).
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Lemma 10.17, printed p. 351 (the parallel reduction to
  `MA`, with the integral over `K`).
