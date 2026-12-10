# A cyclic vector of a minimal principal series deep in the positive chamber

`MinimalPrincipalSeriesCyclicVectorStatement` concerns minimal principal series whose
exponent lies deep in the positive chamber. The setting:

- `R : RealReductiveGroup 𝔸 G` is a linear real reductive group of inner type, with
  `K = R.maximalCompact`;
- `P` is a minimal parabolic pair (`P.IsMinimal`);
- `d : MinimalPrincipalSeriesData P` consists of an irreducible unitary
  finite-dimensional representation `σ = d.inducing` of the zero Levi subgroup and an
  exponent `ν = d.exponent ∈ 𝔞*_ℂ`.

Assume that `ν - ρ` lies in `P.positiveConeTranslate 0`, where `ρ = P.rho` is regarded
as a complex form by `ParabolicPair.ComplexDual.ofReal`. That is, `Re (ν - ρ)(H_α) > 0`
for every positive restricted root `α` and every `H_α ∈ 𝔞` dual to `α` for the trace
form. Then some vector `x` in the Harish-Chandra space of `d.frechetRepresentation` has
a dense `G`-span: the closure of the complex linear span of the vectors `g x`,
`g ∈ G`, is the whole induced space. The vectors of the Harish-Chandra space
`harishChandraSpace R d.frechetRepresentation` are the smooth `K`-finite vectors.

## Conventions

The Library's induced space `P.normalizedInductionSpace σ ν` is the closure, in
`L²(K, σ.Space)` for the normalized Haar measure of `K`, of the restrictions to `K` of
the smooth covariant functions `P.normalizedInductionSmooth σ ν`. These are the
functions `F : G → σ.Space` with `F(g m a n) = a^{-(ν+ρ)} σ(m)⁻¹ F(g)` that are
smooth: all iterated derivatives along the one-parameter subgroups `t ↦ g exp (t X)`
exist and are continuous. The group `G` acts on them by left translation. The
substitution `f(g) = F(g⁻¹)` maps them bijectively onto Wallach's smooth functions
with `f(n m a g) = a^{ν+ρ} σ(m) f(g)` (5.2.1, printed p. 140), and it interchanges
left translation with right translation, through which `G` acts on Wallach's model.
Inversion preserves the normalized Haar measure of `K`, so the substitution preserves
the compact `L²` norms. It therefore extends to a `G`-equivariant unitary isomorphism
from the Library's completion onto Wallach's Hilbert completion `H`, and Wallach's
`I_{P,σ,ν}` is the `K`-finite `(𝔤, K)`-module inside `H`. The parameter `ν` and the
positive roots are the same in both models. So the region of the statement lies inside
Wallach's Langlands data `Re (ν, α) > 0` for the positive roots `α`, because `ρ` is
itself strictly positive on them.

## Source

Wallach, *Real Reductive Groups I* (1988), 5.3.1–5.3.4, printed pp. 144–148, and
Theorem 5.4.1 (1) with its proof in 5.4.2, printed pp. 149–150. Wallach shows the
following for Langlands data. The Langlands intertwining operator `J` is nonzero
(5.3.1–5.3.4). Every `K`-finite vector `f` with `J f ≠ 0` generates the
Harish-Chandra module (5.4.1 (1)). The proof in 5.4.2 pairs a vector orthogonal to the
closed span of the `G`-translates of `f` against `a_t f` and takes the limit of
Theorem 5.3.4 along a regular ray `a_t = exp(t h)`.

Throughout Chapter 5 Wallach assumes `G° = ⁰(G°)` (5.1.1, printed p. 138): the
identity component has no split central part. The Lean statement allows a split
central part, for instance `GL₂(ℝ)`. The transfer goes through Wallach 2.2.2, printed
pp. 48–49. For a group of inner type every `Ad(g)` is an inner automorphism of `𝔤_ℂ`,
so it fixes the center of `𝔤`; hence `G` equals Wallach's `G⁺` (2.2.1), and by the
lemma of 2.2.2 the map `(s, g) ↦ s g` is an isomorphism `S × ⁰G → G`, where `S` is
the standard split component. The group `S` is central and lies in the split
part `A` of the minimal parabolic, and the restricted roots and `ρ` vanish on its Lie
algebra. By the covariance `F(g a) = a^{-(ν+ρ)} F(g)`, each `s ∈ S` acts on the induced
space by the scalar `s^{ν}`. Restriction of functions to `⁰G` identifies the compact
pictures of the induced spaces of `G` and of `⁰G`, with the same `K`-norm, and turns
`G`-orbit spans into `⁰G`-orbit spans up to these scalars. So the cyclicity statement
for `⁰G`, which satisfies Wallach's hypothesis, gives the statement for `G`.

For a minimal parabolic pair the zero Levi subgroup is compact, so every irreducible
unitary representation of it is tempered (2.2.4). Hence every exponent in the
open positive chamber gives Langlands data, and Wallach's theorem covers that whole
chamber. The statement asks only for the smaller region `Re (ν - ρ)` strictly
positive, where the intertwining integral over `N̄` converges by a direct estimate.
Write `n̄ = k(n̄) m a(n̄) n` in the decomposition `G = K M A N`; then `a(n̄)` is the
reciprocal of Wallach's split factor of `n̄⁻¹` for `G = N A K`. For a smooth
covariant `F`, covariance and unitarity of `σ` give
`‖F(n̄)‖ = a(n̄)^{-(Re ν + ρ)} ‖F(k(n̄))‖ ≤ (sup_{k ∈ K} ‖F(k)‖) · a(n̄)^{-2ρ}`. The
inequality uses `(Re ν - ρ)(log a(n̄)) ≥ 0`, which follows from the lemma of 3.A.2.3
(printed pp. 105–106) by contracting `n̄` to the identity under conjugation by a
dominant ray in `A`. The majorant is integrable: the second integration formula of
2.4.5 (printed p. 64), applied to the constant function `1` on `K`, gives
`∫_{N̄} a(n̄)^{-2ρ} dn̄ = 1` for a suitable Haar measure on `N̄`, after the inversion
`n̄ ↦ n̄⁻¹`, which preserves that measure. For a scalar pairing `⟨F(n̄), v⟩` the
majorant is multiplied by `‖v‖`. This avoids the convergence theory of the integral
on the whole chamber.

The statement is topological: it asserts a dense `G`-span. Together with the
admissibility hypothesis `IsAdmissibleLC d.frechetRepresentation.action
R.maximalCompact`, which holds by compact Frobenius reciprocity (Wallach 5.2.2,
printed pp. 140–141), part (iii) of `admissibleFiniteVectorsSmooth` (the
correspondence between closed invariant subspaces and `(𝔤_ℂ, K)`-submodules) turns
a dense `G`-span of a smooth `K`-finite vector `x` into algebraic generation: the
`(𝔤_ℂ, K)`-submodule generated by `x` is the whole Harish-Chandra space.

This file states the theorem and does not prove it.
