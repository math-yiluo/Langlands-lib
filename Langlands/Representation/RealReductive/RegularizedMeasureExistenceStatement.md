# Functions with the traces of a central measure on `K`

Module `Langlands.Representation.RealReductive.RegularizedMeasureExistenceStatement`,
statement `Langlands.RealReductive.RegularizedMeasureExistenceStatement`. Nothing is
proved here.

Let `φ` be a continuous, `K`-finite class function on `K` such that the measure `φ dk` has
trace `0` on every irreducible admissible representation on which the Casimir element acts
by a scalar other than one value `c`. Then `φ dk` has, on all admissible representations of
finite length, the traces of a smooth, compactly supported, bi-`K`-finite function on `G`
with support in any given neighbourhood of `K`. This is the existence half next to
`RegularizedMeasureOrbitalStatement`, which gives the orbital integrals of such a function.

## Statement

Assume that `G` is the group of real points of a connected reductive group over `ℝ`
(`R.IsConnectedRealPoints`), that `G` is connected as a topological space, and that
`⁰G = G` (`R.zeroGroup = ⊤`). Let `K = R.maximalCompact` and `dk = R.maximalCompactHaar`,
the Haar measure of `K` of total mass one. The data and hypotheses are:

- a basis `Y = (Y_a)_{a < N}` of `𝔤 = R.lieAlgebra`, orthonormal for the positive definite
  trace form `R.lieTraceForm`, and signs `s` with `s_a = 1` and `Y_a ∈ 𝔭`, or `s_a = −1`
  and `Y_a ∈ 𝔨₀` (such a basis exists by `exists_adapted_orthonormal_basis`, module
  `Langlands.Representation.RealReductive.CasimirElement`). The Casimir element is
  `Ω = R.casimir Y s = ∑_a s_a Y_a²` in `U(𝔤_ℂ)`; it is the Casimir element of the
  invariant form equal to the trace form on `𝔭` and to its negative on `𝔨₀`;
- a function `φ : G → ℂ` that is continuous on `K`, satisfies `φ(k x k⁻¹) = φ(x)` for
  `k, x ∈ K`, and is `K`-finite on `K` (the functions `x ↦ φ(k x)` on `K` span a finitely
  generated `ℂ`-module), written as in `RegularizedMeasureOrbitalStatement`;
- a number `c ∈ ℂ` such that, for every admissible Hilbert representation `V` of `G` with
  Harish-Chandra module `(ρ, dπ)` that is irreducible
  (`(GKModule.ofRepresentation V.toFrechet ρ dπ h).IsIrreducible`) and on which `dπ(Ω)`
  acts as a scalar `c' ≠ c`, `HasTraceOn V.action R.maximalCompact R.maximalCompactHaar φ 0`
  holds: `∫_K φ(k) π(k) dk` is trace class with trace `0`;
- a Haar measure `μ` on `⁰G = G` and a neighbourhood `W` of `K` in `G`.

Then there is `f : G → ℂ`, smooth for the charted structure `R.expChartedSpace`, with
compact support, `tsupport f ⊆ W`, and bi-`K`-finite (the functions `g ↦ f(k₁ g k₂)` span a
finitely generated `ℂ`-module), such that for every admissible Hilbert representation `V`
whose Harish-Chandra module has finite length there is `c'' ∈ ℂ` with
`HasTraceOn V.action R.maximalCompact R.maximalCompactHaar φ c''` and
`HasTraceOn V.action R.zeroGroup μ f c''`. The conclusion has the form of the trace
hypothesis of `RegularizedMeasureOrbitalStatement`, and the smoothness, support and
finiteness conditions are written as in `EulerPoincareOrbitalStatement`.

## Scope

The hypotheses on `G` are those of `EulerPoincareOrbitalStatement`. The scalar by which
`dπ(Ω)` acts is the value of the infinitesimal character on `Ω`; the hypothesis uses only
this value, not the whole infinitesimal character.

`Ω` must be the Casimir element of a nondegenerate form, as it is here. For `Ω = 0` and
`c = 0` the hypothesis would be empty and the statement false for non-compact `G` (take
`φ = 1`): the trace of `φ dk` on a
principal series `I(σ, λ)` depends only on the restriction of `I(σ, λ)` to `K`, which does
not depend on `λ`, while the trace of `π(f)` on `I(σ, λ)` is a Paley–Wiener function of
`λ`, which is constant only if it is `0`.

The statement does not assume an elliptic regular element.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  607–616, §3, pp. 610–611: Arthur's multipliers, and Proposition 4, p. 611: for a
  `K`-finite measure `ϕ` on `K` and a multiplier `φ̂` that is the transform of a smooth,
  compactly supported, Weyl-invariant density on the Cartan space (after Arthur's
  Theorem III.4.2), there is `f ∈ C_c^∞(G, K)` with `π(f) = φ̂(ν_π) π(ϕ)` for every
  irreducible admissible `π` with infinitesimal character `ν_π`. The general multipliers
  of §3, p. 610, act on smooth test functions only: the constant multiplier `1`, the
  transform of the Dirac mass at `0`, would give a smooth compactly supported `f` with the
  traces of `dk` on `SL₂(ℝ)`, whose trace would be `1` on the whole spherical unitary
  principal series, contrary to the decay of a Paley–Wiener transform.
  Proposition 5, p. 611, applies Proposition 4 to the conjugate `conj ϕ_{P,γ}` of the index
  measure, whose traces vanish off one infinitesimal character by Proposition 2, p. 610:
  `tr π(conj f_{P,γ}) = I(π; P, γ)` for admissible `π` of finite length. Labesse
  conjugates the measure and the test function in the trace; here `φ` and `f` are in the
  convention that integrates `φ(k) π(k)` and `f(g) π(g)`. Source ID
  `labesse-1991-pseudo-coefficients-tres-cuspidaux`.
- The statement is item S10.5‴ (X6) of the design note
  `notes/representation/real-reductive-groups-design.md`. It uses one value of the
  Casimir element in place of Labesse's infinitesimal character.

## Derivation

The route of the design note (S10.5‴, X6) uses the multiplier item S11.0
(`KFiniteMultiplierStatement`) of the design note, whose multipliers depend on the value
`χ(Ω)` of an infinitesimal character `χ` on the same `Ω`. Its clauses (M1), (M3) and (M4)
are used.

1. `K` is compact and `W` is a neighbourhood of `K`, so there is `r > 0` with
   `K · exp(𝔭_r) ⊆ W`, where `𝔭_r` is the ball of radius `r` in `𝔭`.
2. By (M4), there is a Casimir multiplier `α`, `α̂(χ) = H_h(χ(Ω))`, of radius at most `r`,
   with `α̂(χ) = 1` whenever `χ(Ω) = c`. Put `f = (φ dk)_α`. By (M3), `f` is supported in
   `K · exp(𝔭_r) ⊆ W`; it is smooth, compactly supported and bi-`K`-finite because
   `φ dk` is `K`-finite on both sides.
3. By (M1), for irreducible `V` with infinitesimal character `χ_V`,
   `tr π(f) = α̂(χ_V) · tr π(φ dk)`. If `χ_V(Ω) = c`, then `α̂(χ_V) = 1`. Otherwise
   `tr π(φ dk) = 0` by the hypothesis, and both traces vanish. So the traces agree on
   every irreducible `V`.
4. For `V` of finite length, both traces are additive along a composition series of the
   Harish-Chandra module: the subquotients are realized on closed invariant subspaces of
   `V` and their quotients, and `π(f)` and `∫_K φ(k) π(k) dk` preserve these subspaces.

The statement itself needs no Lean form of S11.0, but this route to its proof does.

## Use

The statement applies directly to a density whose traces vanish off one Casimir value.
For the index density `φ_E` this holds when the shifted compact Casimir `Ω_𝔨 − Z` acts on
`E` by one scalar `c_E`, in particular for irreducible `E`; then
`IndexMeasureTraceStatement`, `IndexDensityStatement` and
`DolbeaultCasimirVanishingStatement` (module
`Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement`) give the
hypothesis with `c = c_E`. It can fail for reducible `E`: for `G = K = U(1)`, the zero
grading and `E` the sum of the characters `1` and `z`, the index density is `1 + z⁻¹`, and
its trace is `1` on each of the characters `1` and `z`, whose Casimir values differ. For
reducible `E`, the statement is applied to each irreducible `K`-summand `E_j` at its own
value `c_{E_j}`, with the same `μ` and `W`, and the functions are summed. This gives
`IndexFunctionExistenceStatement`; the steps are in its Markdown. Likewise, the
Euler–Poincaré measure of an irreducible finite-dimensional representation `F` has traces
vanishing off the Casimir value of `F^∨`; a general `F` is handled through a composition
series, the Euler–Poincaré measures being additive in `F`.
