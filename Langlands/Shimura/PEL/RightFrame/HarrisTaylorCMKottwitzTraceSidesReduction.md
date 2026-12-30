# Kottwitz's (5.1)–(5.3) on the Harris CM tower from the two sides of (4.1)

> **Conditional reduction.** The earlier CM chart in this reduction requires a separate justification. Keep all premises explicit. For a trace at `vθ` on the normalized tower the right-frame test has index `θ.comp (starRingEnd ℂ)`. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

Module `Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSidesReduction`. It
contains:

- `AlgebraInvolution.AlgebraicRepresentation.isIrreducible_act_of_algebraicClosure`
  (namespace `Langlands.Shimura`), a theorem;
- `RightFrame.CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement` (namespace
  `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`), a proposition: an implication to
  `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement`;
- `RightFrame.cmHarrisKottwitzMatchedHeckeFrobeniusTraceReduction`, a theorem proving it.

Both theorems are proved and use only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Irreducibility over an algebraically closed extension

Let `σ` be an algebra involution over a field `R`, `W` a finite-dimensional `R`-vector space
and `ρ : σ.AlgebraicRepresentation W`. If the action of the similitude points `σ(R̄)` on
`R̄ ⊗_R W` is irreducible, with `R̄ = AlgebraicClosure R`, then for every algebraically closed
field `E` with an `R`-algebra structure the action of `σ(E)` on `E ⊗_R W` is irreducible.

Proof. Take an `R`-embedding `ψ : R̄ → E` (`IsAlgClosed.lift`) and
`Φ = ψ ⊗ id : R̄ ⊗ W → E ⊗ W`; it is `ψ`-semilinear and intertwines `ρ(g)` with `ρ(ψ(g))`
(`ρ.naturality`). By Burnside's theorem
(`Langlands.LinearAlgebra.irreducibleRepresentationSpan_proof`) the operators `ρ(g)`,
`g ∈ σ(R̄)`, span `End_{R̄}(R̄ ⊗ W)`. Induction on the span gives, for every `R̄`-linear `T`, an
`L` in the `E`-span of the operators of `σ(E)` with `L ∘ Φ = Φ ∘ T`. Both spaces are nonzero:
`R̄ ⊗ W` is nonzero by irreducibility, so `W ≠ 0` and `E ⊗ W ≠ 0` (`Module.finrank_baseChange`).
Let `S` be a nonzero invariant subspace of `E ⊗ W` and `x ∈ S` nonzero, with nonzero coordinate
`i₀` in the basis `1 ⊗ b_i` from a basis `b` of `W`. For `w ∈ W`, the operator
`T = b*_{i₀}(·) (1 ⊗ w)` gives `L x = x_{i₀} (1 ⊗ w)`, and `L x ∈ S` since `S` is stable under
the span of the operators. So `1 ⊗ w ∈ S` for every `w`, and `S = E ⊗ W`.

## `CMHarrisKottwitzMatchedHeckeFrobeniusTraceReductionStatement`

In the parameter telescope of `HarrisTaylorCMKottwitzMatchedHeckeTrace` (universes `wS`,
`wR`), the proposition is the implication

1. `CMHarrisKottwitzLefschetzGeometricSideStatement.{wS, wR} …` (the geometric side), and
2. `CMHarrisKottwitzSpectralSideStatement.{wS, wR} …` (the spectral side), and
3. `KottwitzReal.HarrisArchimedeanFactorStatement.{0, 0, 0, 0, 0} D C ρ` for every `K`-algebra
   structure on `ℂ`, and
4. `KottwitzReal.HarrisKottwitzRealTestsStatement.{0, 0, 0, 0, 0} D C ρ` for every `K`-algebra
   structure on `ℂ`

imply `CMHarrisKottwitzMatchedHeckeFrobeniusTraceStatement.{wS, wR} …`. The propositions 1 and
2 are stated in `HarrisTaylorCMKottwitzTraceSides`, 3 in `HarrisKottwitzArchimedeanFactor` and
4 in `HarrisKottwitzRealTests`.

## The proof of `cmHarrisKottwitzMatchedHeckeFrobeniusTraceReduction`

Assume the four inputs and the hypotheses of the target: every nonzero element of `A` is a
unit, `3 ≤ n` or there is a second real place, and `ρ` is irreducible over `K̄`. Fix `s` and
`c`.

1. The geometric side gives the finite set `S`, which is the set of the conclusion.
2. Fix the data `p₀ ∉ S`, `c'`, `K^{p₀}`, `hsplit`, `θ`, `j > 0`, `T`, `B` with
   `StableOrbitalMatchingIdentity B`, and `λ` above `ℓ ≠ p₀`. Let `ι : K_λ → ℂ` be
   `coefficientCompletionEmbedding λ` followed by `padicAlgClComplexEquiv`, and make `ℂ` a
   `K`-algebra through `K → K_λ → ℂ`.
3. The lemma above with `E = ℂ` turns the irreducibility over `K̄` into
   `KottwitzReal.IsIrreducibleCoefficient D ρ`.
4. The real tests give the central character `χ` of `ℂ ⊗_K W`, a positive component count and,
   for the Haar measure `μ₁` on `G₁` of `KottwitzReal.exists_isHaarMeasure_normOne`, a packet
   `packet : Fin m → RealRepresentation`, `m > 0`, complete and pairwise inequivalent, with
   signed pseudo-coefficients `fInf`. Their average `f_∞` has
   `HasStableOrbitalValues D C ρ μ₁ f_∞`, and
   `tr P(f_∞) = ep(P ⊗ ξ) / (m · |π₀(G(ℝ)/Z(ℝ))|)` for every `P` with central character `χ⁻¹`.
5. The archimedean factor gives `m · |π₀(G(ℝ)/Z(ℝ))| = n`.
6. The geometric side, at this data and `f_∞`, gives `μ_H` with `IsProductHaar μ₁ K_U μ_H` and
   `Γ` with `ι(Lef) = |ker¹(ℚ, G)| · Γ.value`, where `Lef` is the alternating trace of
   `h_λ ∘ Φ_v^j`.
7. The spectral side with `f = B.fj`, `N = m · |π₀(G(ℝ)/Z(ℝ))|`, the same `μ_H` and the same `Γ`
   gives `ι(∑ (−1)^i tr(h_λ ∘ f_j)) = N · |ker¹(ℚ, G)| · Γ.value`.
8. So `ι(n · Lef) = n · |ker¹(ℚ, G)| · Γ.value = ι(∑ (−1)^i tr(h_λ ∘ f_j))`, and `ι` is
   injective.

## Origin

R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), registered as `kottwitz-1992-lambda-adic-simple-shimura`: §§3–5,
printed pp. 659–663. Kottwitz compares the Lefschetz number with the trace of `h^{p₀} f_j`
through the geometric side of the trace formula (4.1), with the test function `f_∞` of Lemmas
3.1 and 3.2 at infinity; the factor `N_∞` of Lemma 3.2 is `n` for the Harris signatures. The
reduction is an internal derivation following that comparison: it adds no mathematical claim
beyond the four inputs it names. The irreducibility lemma is Burnside's theorem applied as in
the standard argument that absolute irreducibility is preserved under extension of
algebraically closed fields.
