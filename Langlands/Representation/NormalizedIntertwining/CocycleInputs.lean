import Langlands.Representation.NormalizedIntertwining.Cocycle
import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.PairFactorExistence

/-!
# Inputs of the cocycle relation of the normalized intertwining operators

Statements: the composition of convergent intertwining integrals for length-additive
products (Waldspurger 2003, IV.1 (12)), the rank-one inverse relation
`N(t, tπ, ts) ∘ N(t, π, s) = N(t², π, s)` of the normalized operators for an adjacent
transposition `t` (Shahidi 1983, Theorem 3.1 (a), (c)), and the reduction of
`NormalizedCocycleStatement` (Mœglin–Waldspurger 1989, §I.1 (1)) to these two and the
existence statements `UnnormalizedPresentationExistence` and
`InversionPairFactorsExistence`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- Composition of convergent intertwining integrals for length-additive products
(Waldspurger 2003, IV.1 (12)): for irreducible admissible blocks `π`, permutations `σ`, `σ'`
with `ℓ(σ'σ) = ℓ(σ) + ℓ(σ')` (lengths counted by `permutationInversions`) and a parameter `s`,
if `A₁`, `A₂`, `A₃` are the convergent intertwining integrals, for the Haar measure `ν`
self-dual for `ψ`, of `σ` on `π` at `s`, of `σ'` on `σπ` at `σs` and of `σ'σ` on `π` at `s`,
then `A₂ ∘ A₁ = A₃`. -/
def IntegralCocycleStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (σ σ' : Equiv.Perm (Fin B.length)),
      (permutationInversions B.length (σ' * σ)).card =
        (permutationInversions B.length σ).card + (permutationInversions B.length σ').card →
    ∀ (s : Fin B.length → ℂ)
      (A₁ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
        (permutedParameter σ s))
      (A₂ : InducedMap F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ s)
        (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π))
        (permutedParameter (B := permutedShape B σ) σ' (permutedParameter σ s)))
      (A₃ : InducedMap F.canonicalTopologicalData B π s (permutedBlocks (σ' * σ) π)
        (permutedParameter (σ' * σ) s)),
      letI := F.canonicalTopologicalData.topology
      letI : MeasurableSpace F.Carrier := borel F.Carrier
      IsIntertwiningIntegral ν.val.measure σ π s A₁ →
      IsIntertwiningIntegral ν.val.measure (B := permutedShape B σ) σ' (permutedBlocks σ π)
        (permutedParameter σ s) A₂ →
      IsIntertwiningIntegral ν.val.measure (σ' * σ) π s A₃ →
      A₂.comp A₁ = A₃

/-- The rank-one inverse relation `N(t, tπ, ts) ∘ N(t, π, s) = N(t², π, s)` for an adjacent
transposition `t = (i j)`, `j = i + 1` (Shahidi 1983, Theorem 3.1 (a), (c)), in the cleared
form of `NormalizedCocycleStatement` with `σ = σ' = t`: for presentations `P₁` of `N(t, π, ·)`,
`Q` of `N(t, tπ, ·)` and `P₃` of `N(t * t, π, ·)`,
`den₃(χ_s) • Q.num (ts) ∘ P₁.num s = (den₁(χ_s) den_Q(χ_{ts})) • P₃.num s` for every `s`. -/
def NormalizedAdjacentInverseStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ (i j : Fin B.length), (j : ℕ) = i + 1 →
    ∀ (P₁ : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
        (permutedParameter (Equiv.swap i j)))
      (Q : RationalFamily (permutedBlocks (Equiv.swap i j) π)
        (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
          (permutedBlocks (Equiv.swap i j) π)) id
        (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)))
      (P₃ : RationalFamily π (permutedBlocks (Equiv.swap i j * Equiv.swap i j) π) id
        (permutedParameter (Equiv.swap i j * Equiv.swap i j))),
      IsNormalizedPresentation F ψ ν (Equiv.swap i j) π P₁ →
      IsNormalizedPresentation F ψ ν (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
        (permutedBlocks (Equiv.swap i j) π) Q →
      IsNormalizedPresentation F ψ ν (Equiv.swap i j * Equiv.swap i j) π P₃ →
      ∀ s : Fin B.length → ℂ,
        P₃.denAt s • (Q.num (permutedParameter (Equiv.swap i j) s)).comp (P₁.num s) =
          (P₁.denAt s * Q.denAt (permutedParameter (Equiv.swap i j) s)) • P₃.num s

/-- The reduction of the cocycle relation `NormalizedCocycleStatement` (Mœglin–Waldspurger
1989, §I.1 (1)) to the existence of presentations of `M(σ, π, ·)`, the existence of the pair
factors of `r(σ, π, ·)`, the length-additive composition of convergent intertwining integrals
and the rank-one inverse relation, all at the universes `uF`, `uV`. -/
def NormalizedCocycleReductionStatement : Prop :=
  UnnormalizedPresentationExistence.{uF, uV} →
    InversionPairFactorsExistence.{uF, uV} →
    IntegralCocycleStatement.{uF, uV} →
    NormalizedAdjacentInverseStatement.{uF, uV} →
    NormalizedCocycleStatement.{uF, uV}

end Langlands.NormalizedIntertwining
