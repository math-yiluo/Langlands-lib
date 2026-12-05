import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-!
# Existence of the Rankin–Selberg factors of the normalizing factor

For irreducible admissible blocks `π_1, …, π_m` and `σ ∈ S_m`, the Rankin–Selberg
L-polynomials and ε-monomials of the pairs `π_i × π̃_j`, `(i, j) ∈ inv(σ)`, through
Langlands data (Jacquet–Piatetski-Shapiro–Shalika 1983, §9; Mœglin–Waldspurger 1989, §I.1,
p. 607, and §I.2 (5)) exist. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

/-- The pair factors entering `r(σ, π, s)` exist for irreducible admissible blocks. -/
def InversionPairFactorsExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ),
        IsInversionPairFactors.{uF, uV} F ψ ν σ π L e

end Langlands.NormalizedIntertwining
