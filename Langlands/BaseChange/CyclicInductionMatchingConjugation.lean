import Langlands.BaseChange.CyclicInductionConjugation
import Langlands.BaseChange.CyclicInductionRankTransport

/-! # Invariance of matching under conjugation in the inducing group -/
noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory QuotientIntegration TraceFormula Unramified ValuativeRel

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

open JacquetLanglands

/-- Matching at an inducing conjugate gives matching at the original point. -/
def CyclicInductionMatchingConjugationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier] {r n m : ℕ}
    (b : Module.Basis (Fin r) F.Carrier E.Carrier) (h : n = m * r)
    (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
    ∀ (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (a : E.Carrier)
      (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
      (μ' : Measure (GeneralLinear m E.Carrier)) [μ'.IsHaarMeasure]
      (φ : GeneralLinear n F.Carrier → ℂ) (f : GeneralLinear m E.Carrier → ℂ)
      (γ x : GeneralLinear m E.Carrier), IsRegularSemisimple (restrictionEmbedding b m γ) →
    KappaMatchAtRank F E b h κ σ a μ μ' φ f (x⁻¹ * γ * x) →
    KappaMatchAtRank F E b h κ σ a μ μ' φ f γ

set_option maxHeartbeats 900000 in
theorem cyclicInductionMatchingConjugationAtRank : CyclicInductionMatchingConjugationStatement.{u,v} := by
  intro p _ F E _ _ _ r n m b h κ hκ σ a μ _ μ' _ φ f γ x hreg hm
  let ρ := GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr h)
  let μG := μ.map ρ
  let : μG.IsHaarMeasure := ρ.isHaarMeasure_map μ
  apply (kappaMatchAtRank_iff F E b h κ σ a μ μ' φ f γ).mpr
  exact cyclicInductionMatchingConjugation F E b κ hκ σ a μG μ' (φ ∘ ρ.symm) f x γ hreg
    ((kappaMatchAtRank_iff F E b h κ σ a μ μ' φ f _).mp hm)

end Langlands.BaseChange
