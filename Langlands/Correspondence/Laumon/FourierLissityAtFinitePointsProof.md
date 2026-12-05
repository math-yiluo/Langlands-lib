# Lissity of the arithmetic Fourier transform at the closed points of the dual line

Module `Langlands.Correspondence.Laumon.FourierLissityAtFinitePointsProof`, namespace
`Langlands.Henniart.Laumon`. It proves

- `fourierLissityAtFinitePoints : FourierLissityAtFinitePointsStatement`

in the universe `u` of the statement, using only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The statement `FourierLissityAtFinitePointsStatement` is in
`Langlands.Correspondence.Laumon.FourierRanks`. It is G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
Corollaire (2.3.1.2), p. 159.

## Statement

`k` is a finite field, `ℓ` a prime with `ℓ ≠ char(k)`, `ψ : k → ℚ̄_ℓ^×` a nontrivial additive
character and `K` a bounded constructible complex on the affine line `A = fourierLine k` with
coefficients in `ℚ̄_ℓ` whose Weil realization is perverse (`WeilComplex.IsCurvePerverse`). Let
`K' = FTψ(K)` (`boundedConstructibleArithmeticFourier k ℓ ψ`), on the dual line, also modelled
by `fourierLine k`.

- For every finite extension `k₁` of `k` and every `a₁ ∈ k₁` with `a₁ ≠ 0`, let `K₁` be the
  pullback of `K` to `A_{k₁}` (`fourierBaseChange`), `ψ₁ = ψ ∘ Tr_{k₁/k}` (`traceCharacter`) and
  `V₁` the slope-one summand of the local monodromy at `∞` of `𝓗⁻¹K₁`, a representation of the
  absolute Galois group of `k₁((1/x))`. Then `K'` is lisse at the closed point under `a₁`
  (`fourierBaseChangePoint k k₁ a₁`) if and only if `V₁ = 0`, or there is a real
  `ε ∈ [0, 1/dim V₁[` such that the twist `V₁ ⊗ Lψ₁(a₁ x)` (`slopeOneTwistedSubspace` inside
  `infinityTwistedMonodromy`) has no nonzero vector fixed by the upper ramification group
  `G^{1-ε}` of `k₁((1/x))`.
- `K'` is lisse at the origin (`fourierPoint k 0`) if and only if the local monodromy at `∞` of
  `𝓗⁻¹K` has no nonzero slope-`μ` summand for any `μ < 1`.

Lissity at a point (`IsLisseAtPoint`) means that every cohomology sheaf of `K'` is lisse on one
open neighbourhood of the point.

## Proof

The theorem applies `fourierLissityAtFinitePoints_of_conductorFormulas` of
`Langlands.Correspondence.Laumon.FourierLissityReduction` to proofs of its six hypotheses. One of
them, `PerverseInfinityDegreeStatement`, is obtained from `perverseInfinityDegree_of_inputs` of
`Langlands.Correspondence.Laumon.PerverseInfinityDegreeReduction` applied to proofs of
`ClosedStalkVanishingStatement` and `InfinityMonodromyRankStatement`.

| Hypothesis | Proof | Module |
|---|---|---|
| `CurvePerverseLissityStatement` (Laumon, Lemme (2.2.1.1), p. 155) | `curvePerverseLissity` | `Langlands.Correspondence.Laumon.CurvePerverseLissity` |
| `FourierLocalRankStatement` (Laumon, Proposition (2.3.1.1), pp. 158–159) | `fourierLocalRank` | `Langlands.Correspondence.Laumon.FourierLocalRankProof` |
| `SwanOneTensorStatement` (Laumon, Proposition (2.1.2.7)(ii), pp. 153–154) | `swanOneTensor` | `Langlands.Correspondence.Laumon.SwanOneTensorProof` |
| `PerverseInfinityDegreeStatement` (the local monodromy at `∞` of `𝓗ⁿK` vanishes for `n ≠ -1`) | `perverseInfinityDegree_of_inputs closedStalkVanishing infinityMonodromyRank` | `Langlands.Correspondence.Laumon.PerverseInfinityDegreeReduction` |
| `ClosedStalkVanishingStatement` | `closedStalkVanishing` | `Langlands.Correspondence.Laumon.ClosedStalkVanishingProof` |
| `InfinityMonodromyRankStatement` (the local monodromy at `∞` of `𝓗ⁿK` has the generic rank) | `infinityMonodromyRank` | `Langlands.Correspondence.Laumon.InfinityMonodromyRankProof` |
| `InfinitySlopeBaseChangeStatement` (slope dimensions at `∞` do not change under a finite extension of the constants) | `infinitySlopeBaseChange` | `Langlands.Correspondence.Laumon.InfinitySlopeBaseChangeProof` |
| `InfinityKernelLineStatement` (the kernels `Lψ(a x)` at `∞` form an additive family of character lines, of Swan conductor one for `a ≠ 0`) | `infinityKernelLine` | `Langlands.Correspondence.Laumon.InfinityKernelLineProof` |

The page `FourierLissityReduction.md` describes how the reduction combines the hypotheses. It
follows Laumon's proof of the corollary, which deduces it from Lemme (2.2.1.1) and
Proposition (2.3.1.1). By Lemme (2.2.1.1), `K'` is lisse at a closed point `z` exactly when its
signed stalk rank `r_z(K')` there equals its generic rank `r(K')`. Only `𝓗⁻¹K` contributes to
the local monodromy at `∞` (`PerverseInfinityDegreeStatement`), so the signed invariants there
are minus those of `V = (𝓗⁻¹K)_{η_∞}` (and of `(𝓗⁻¹K₁)_{η_∞}` for `K₁`), and formulas (ii) and
(iii) of Proposition (2.3.1.1) read:

- at the point `z` under `a₁ ≠ 0`, with `V₁` as in the statement,
  `r_z(K') − r(K') = dim V₁ − Swan(V₁ ⊗ Lψ₁(a₁ x))` (formula (ii) is stated with the slope-one
  rank of `V` over `k`, which equals `dim V₁` by `InfinitySlopeBaseChangeStatement`);
- at the origin, `r_0(K') − r(K') = Σ_{μ ∈ [0,1[} (1 − μ) dim V_μ`, where `V_μ` is the
  slope-`μ` summand of `V`.

At the origin the difference vanishes exactly when `V` has no slope `< 1`. At a nonzero point the
two ranks agree exactly when `Swan(V₁ ⊗ Lψ₁(a₁ x)) = dim V₁`. This holds when `V₁ = 0`; for
`V₁ ≠ 0`, Proposition (2.1.2.7)(ii) characterizes it by the existence of `ε ∈ [0, 1/dim V₁[`
such that `V₁ ⊗ Lψ₁(a₁ x)` has no nonzero vector fixed by `G^{1-ε}`. In the reduction this
equivalence is `neg_slopeOneTwistedSwan_eq_iff`, stated with the signed conductor as
`-slopeOneTwistedSwan = dim V₁`. The page `PerverseInfinityDegreeReduction.md` explains the
reduction to the degree `-1`.
