import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-!
# Normalized local intertwining operators of `GL_N`

Mœglin–Waldspurger (1989), §I.1, p. 607: `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, with the
unnormalized operator `M` taken for the Haar measure on `F` that is self-dual for `ψ`, and
`r` the Rankin–Selberg normalizing factor. A rational family presents `N` when it is
`r⁻¹ M` after clearing all denominators. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {B : BlockShape N}

/-- `M(σ, π, ·)` for the Haar measure `ν` on `F`: `IsUnnormalizedPresentation` with the
measure of `ν` on the Borel sets of `F`. -/
def IsSelfDualUnnormalizedPresentation (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  letI := F.canonicalTopologicalData.topology
  letI : MeasurableSpace F.Carrier := borel F.Carrier
  IsUnnormalizedPresentation ν.val.measure σ π P

/-- `P` presents MW's normalized operator `N(σ, π, ·) = r(σ, π, ·)⁻¹ M(σ, π, ·)`: for the
Rankin–Selberg pair factors `L`, `e` of the pairs in `inv(σ)` and a presentation `P₀` of
`M(σ, π, ·)` for the self-dual measure, `P.num s / P.den(χ_s)` is
`(normalizingDenominator / normalizingNumerator) · P₀.num s / P₀.den(χ_s)` with all
denominators cleared, for every `s`. -/
def IsNormalizedPresentation (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∃ (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    IsInversionPairFactors F ψ ν σ π L e ∧
      IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀ ∧
      ∀ s : Fin B.length → ℂ,
        (normalizingNumerator F.canonicalTopologicalData σ L s * P₀.denAt s) • P.num s =
          (P.denAt s * normalizingDenominator F.canonicalTopologicalData σ L e s) • P₀.num s

/-- `N(σ, π, ·)` is holomorphic at `s`. -/
def IsNormalizedHolomorphicAt (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) : Prop :=
  IsHolomorphicAt (IsNormalizedPresentation F ψ ν σ π) s

/-- `A` is the value `N(σ, π, s) : I(π, s) → I(σπ, σs)` at a point `s` of holomorphy. -/
def IsNormalizedValue (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)
    (A : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π)
      (permutedParameter σ s)) : Prop :=
  IsValueAt (IsNormalizedPresentation F ψ ν σ π) s A

end Langlands.NormalizedIntertwining
