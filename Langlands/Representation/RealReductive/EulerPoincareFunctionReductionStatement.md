# Euler–Poincaré functions from Casimir multipliers

Module `Langlands.Representation.RealReductive.EulerPoincareFunctionReductionStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`EulerPoincareFunctionReductionStatement R`, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with a Borel measurable structure on `G` (as the subgroup `⊤`),
and does not prove it. It is the first half of the entry S11.0d of the design note
`notes/representation/real-reductive-groups-design.md`; the second half is
`LefschetzFunctionReductionStatement`.

## Statement

`EulerPoincareFunctionReductionStatement R` is the implication: if
`KFiniteMultiplierStatement R` (the Casimir multipliers) and
`EulerPoincarePrincipleStatement R` (the Euler–Poincaré principle for the measure
`tr F(k) det(1 − Ad(k⁻¹) | 𝔭_ℂ) dk` on `K`) hold and `G` is of inner type (`R.IsInnerType`:
`Ad(g)` is an inner automorphism of `𝔤_ℂ` for every `g ∈ G`), then for

- every finite-dimensional Hilbert representation `F` of `G` with Harish-Chandra module
  `(ρF, dF)`,
- every Haar measure `μ` on `G` (on the subgroup `⊤`), and
- every neighbourhood `W` of `K` (`W ∈ nhdsSet K`),

there is `f : G → ℂ`, smooth for the exponential charts, with compact support, `tsupport f ⊆ W`
and bi-`K`-finite (the translates `g ↦ f(k₁ g k₂)` span a finitely generated space), such that
for every Hilbert representation `V` with `IsAdmissibleLC V.action K` whose Harish-Chandra
module `(ρ, dπ)` has finite length, `HasTraceOn V.action ⊤ μ f (R.eulerPoincare ρ dπ ρF dF)`:
`π(f) = ∫_G f(g) π(g) dμ(g)` is trace class with trace `ep(𝔤, K; π ⊗ F)`.

The conclusion is clause (i), with the properties of `f` before it, of
`EulerPoincareOrbitalStatement`, for every group of the linear class of inner type and a Haar
measure on `G` (that statement assumes `G` connected, the real points of a connected group,
and `⁰G = G`, and uses a Haar measure on `⁰G`; connected real points give the inner type,
`connectedRealPointsInnerType`).

The hypothesis of inner type is the setting of the sources, which work in Harish-Chandra's
class (`Ad(G) ⊆ Int(𝔤_ℂ)`). The argument needs it: clause (M1) of
`KFiniteMultiplierStatement` computes `tr π((μ_F)_α)` only for modules on which the whole
centre `Z(𝔤_ℂ)` of `U(𝔤_ℂ)` acts by scalars (`HasSpecifiedInfinitesimalCharacter`), and
without inner type an irreducible admissible representation need not have this property.
For example, `G = O(2) ⊂ GL₂(ℝ)` is of the linear class but not of inner type (`𝔤_ℂ` is
abelian, so its inner automorphisms are trivial, while a reflection acts on `𝔤` by `−1`).
There `Z(𝔤_ℂ) = ℂ[X]`, and `X` acts on each two-dimensional irreducible representation with
the two eigenvalues `±in`, `n ≥ 1`. The universes are those of the two hypotheses: `V` in the third
universe parameter `w`, `F` in the fourth, `w₂`.

## Route of a proof

Let `w` be the scalar by which the Casimir element `Ω` of an invariant form acts on `F`; it is
also the value at `Ω` of the infinitesimal character of `F^∨`. By (M4) of the multiplier
statement there are Casimir multipliers `α_j` of radii tending to `0` with `H_{h_j}(w) = 1`; by
(M3) the support of `(μ_F)_{α_j}` lies in `K · exp(𝔭_{r_j}) ⊆ W` for large `j` (`K` is compact).
Take `f = (μ_F)_α` for such an `α`, with `μ_F = eulerPoincareDensity F · dk ∈ R(𝔤, K)`. A
finite-length `π` has a finite filtration by closed invariant subspaces whose subquotients have
an infinitesimal character `χ`; on such a subquotient, (M1) gives
`tr π((μ_F)_α) = H_h(χ(Ω)) tr π(μ_F) = H_h(χ(Ω)) ep(𝔤, K; π ⊗ F)` by the principle, and the Euler–Poincaré number is `0` unless
`χ = χ_{F^∨}` (Wigner's lemma, `EquivariantWignerStatement`), in which case `H_h(χ(Ω)) = 1`.
Additivity of traces and of Euler–Poincaré numbers along the filtration gives the trace
identity. Wigner's lemma and the additivity are inputs of a proof besides the two hypotheses.

## Examples

- `G = ℝ^×` or `G = ℂ^×`: the Euler–Poincaré density is `0` (`Ad` is trivial), every
  Euler–Poincaré number `ep(𝔤, K; π ⊗ F)` of a finite-length `π` is `0`, and `f = 0` satisfies
  the conclusion; it is `(μ_F)_α` for `μ_F = 0`.

## Sources

- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991):
  Proposition 4, p. 611 (multipliers applied to measures `h dk` on `K`), Proposition 12 and its
  proof, pp. 615–616 (the function `f = (μ_F)_α`, with `α̂(ν_F) = 1`, and the conclusion by the
  vanishing of cohomology for different infinitesimal characters, "comme dans la proposition
  5"), for groups of Harish-Chandra's class.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), proof of Proposition 3.7, pp. 114–115
  (the same construction with Arthur's multipliers).
