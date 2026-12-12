import Langlands.BaseChange.CyclicCompactGermAtRank
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance

/-! # Conjugation of compact germ expansions -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear MeasureTheory QuotientIntegration TraceFormula Unramified ValuativeRel

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- In compatible measures, conjugation scales a normalized compact germ
expansion by the inverse determinant character of the conjugating matrix. -/
def CyclicCompactGermConjugationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p)
    {n s r b : ℕ} (hN : b * (r * s) = n) (hr : 0 < r) (hb : 0 < b)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) (κ : F.Carrierˣ →* Circle)
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (γ x : GeneralLinear n F.Carrier),
    (∀ t ∈ glCentralizer γ, (κ.comp determinant) t = 1) →
    let γ' := twistedConj (MonoidHom.id _) x γ
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (μT' : Measure (glCentralizer γ')) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer γ)))
      (ν' : Measure (LeftQuotient (glCentralizer γ'))),
    IsCompatible (glCentralizer γ) μ μT ν →
    IsCompatible (glCentralizer γ') μ μT' ν' →
    Measure.map (fun t : glCentralizer γ' => t.val) μT' =
      Measure.map (fun t : glCentralizer γ => x⁻¹ * t.val * x) μT →
    ∀ (a : ℤ) (c : F.Carrierˣ) (germs : s.Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ ν a c germs →
    IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ' ν' a c
      (fun part => (κ (determinant x) : ℂ)⁻¹ * germs part)

theorem cyclicCompactGermConjugation : CyclicCompactGermConjugationStatement.{u,v} := by
  intro p _ F n s r b hN hr hb π hπ κ μ _ γ x hκ γ' μT _ _ μT' _ _
    ν ν' hν hν' hmap a c germs hexp
  obtain ⟨hP, A, hA, hPair, hOrb⟩ := hexp
  refine ⟨hP, A, hA, hPair, fun f hf => ?_⟩
  rw [kappaOrbitalIntegral_conj_of_compatible κ μ x rfl hκ μT μT' ν ν' hν hν' hmap,
    hOrb f hf, Finset.mul_sum]
  simp only [mul_assoc]

#check CyclicCompactGermConjugationStatement.{u,v}

end Langlands.BaseChange
