# Lefschetz functions from Casimir multipliers

Module `Langlands.Representation.RealReductive.LefschetzFunctionReductionStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`LefschetzFunctionReductionStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with a Borel measurable structure on `G` (as the subgroup `⊤`),
and does not prove it. It is the twisted half of the entry S11.0d of the design note
`notes/representation/real-reductive-groups-design.md`; the untwisted half derives the
Euler–Poincaré functions of `EulerPoincareOrbitalStatement` (clause (i)) in the same way.

## Statement

`LefschetzFunctionReductionStatement R` is the implication

`KFiniteMultiplierStatement R → TwistedEulerPoincarePrincipleStatement R →
LefschetzFunctionStatement R`,

with the universe levels `.{u, v, w}` and `.{u, v, w, w₂}` (`𝔸`, `G`, the representation `V`,
the representation `F`) shared by the three statements. In words: if the Casimir multipliers
exist and the twisted Euler–Poincaré principle holds (the measure
`tr(θ_F F(k)) det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) dk` on `K` has twisted trace the twisted Euler–Poincaré
number), then for the involution `θ(g) = s(g)⁻¹`, `(F, θ_F)`, a Haar measure on `G` and a
neighbourhood `W` of `K`, there is a smooth bi-`K`-finite `φ` supported in `W` with
`tr(π(φ) I) = ep(θ, π ⊗ F; I, θ_F)` for every admissible `π` of finite length and every
intertwiner `I` of `π` with `π ∘ θ`, `I² = 1`.

## Route of a proof

Take `φ = (μ_{F,θ})_α`, `μ_{F,θ} = lefschetzDensity F θ_F dθ · dk`, with `α` a Casimir
multiplier with `H_h(w) = 1` at the scalar `w` by which `Ω` acts on `F` (given by (M4) of the
multiplier statement) whose radius is so small that the support `K · exp(𝔭_r)` of `φ` given
by (M3) lies in `W` (`K` is compact), for a Casimir form `B` with `B(dθ X, dθ Y) = B(X, Y)`
(the average of any Casimir form over `{1, dθ}` is one, as `dθ` preserves `𝔨` and `𝔭` and
`dθ ∘ Ad(g) = Ad(θ g) ∘ dθ`). The multiplier statement is applied with `σ = θ`, which is a
smooth automorphism preserving `K` (`θ(exp X) = exp(−s(X))`; `s` commutes with `†`). A
finite-length `π` is the finite sum of the generalized eigenspaces of the centre of the
enveloping algebra on its Harish-Chandra module; `I` permutes them, a pair of eigenspaces
exchanged by `I` contributes `0` to both sides, and on an `I`-stable one, filtered by
`I`-stable subquotients with an infinitesimal character `χ`, (M1) and the twisted principle
give `H_h(χ(Ω))` times the twisted Euler–Poincaré number, which vanishes unless
`χ = χ_{F^∨}` (Wigner's lemma, `EquivariantWignerStatement`), where `H_h(χ(Ω)) = 1`.
Wigner's lemma and the additivity of twisted traces and twisted Euler–Poincaré numbers are
inputs of a proof besides the two hypotheses.

## Examples

- `G = ℝ^×`, `θ(x) = x⁻¹`, `F = sgn^m`, `θ_F = ±1`: `μ_{F,θ} = 2 θ_F sgn^m(k) dk` and `w = 0`.
  With the multiplier of the example of `KFiniteMultiplierStatement` (`B(x, y) = 2 x y`,
  profile `h` with `H_h(0) = ∫ h = 1`),
  `φ(ε e^t) = θ_F sgn^m(ε) √2 h(√2 t)` (as `μ_{F,θ} = ∑_ε θ_F sgn^m(ε) δ_ε`); for the Haar
  measure `dx / |x|` and
  `π = sgn^{m'}`, `I = ±1`, `tr(π(φ) I) = θ_F I ∑_ε sgn^{m + m'}(ε) = 2 θ_F I` if `m' ≡ m` and
  `0` otherwise: the twisted Euler–Poincaré numbers of `TwistedEulerPoincarePrincipleStatement`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 12 and its proof, pp. 615–616, for groups of Harish-Chandra's class and an
  automorphism of finite order preserving `K`.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Proposition 3.7 and its proof,
  pp. 114–115, for irreducible tempered representations and the automorphism of order two
  of §3 there.
