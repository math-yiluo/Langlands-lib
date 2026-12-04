import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement

/-! # Open and canonical integral splittings of the Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Propositions 0.1.2 and 0.1.3. The actual parameter-`c`
    cover splits on an open subgroup of the integral group. At tame degree
    it has a unique integral splitting with the three stated restrictions. -/
def KPLocalIntegralSplittingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤
      Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b) → 0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    (∃ D : LocalSplitData (projection σ),
      D.base.toSubgroup ≤ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)) ∧
    (LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
      ∃! D : LocalSplitData (projection σ), IsKPNormalizedIntegralSplitData σ D hn)

end Langlands.KazhdanPatterson
