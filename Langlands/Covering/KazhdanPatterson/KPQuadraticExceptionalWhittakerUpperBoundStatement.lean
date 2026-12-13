import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- The Whittaker rank bound at a fixed double cover of `GL₂`. -/
def KPQuadraticExceptionalWhittakerUpperBoundAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (σ : CentralTwoCocycle (GeneralLinear (1 + 1) F) (rootsOfUnity 2 F))
    (H : Fˣ →* Fˣ →* rootsOfUnity 2 F) (c : ℤ) (hn : ((2 : ℕ) : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
    (hσ : ∀ t v : Fin (1 + 1) → Fˣ,
      σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity 2 F))
    (P : KPPrincipalSeriesCharacter σ D ε),
    IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
    ∀ (g : σ.Extension) (hg : projection σ g = GeneralLinear.permutation (1 + 1) F Fin.revPerm),
    letI := D.topology
    let U := kpIntertwiningSubgroup σ D hn g
    letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
    ∀ (μ : Measure U), μ.IsHaarMeasure →
    ∀ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg), HasKPIntertwiningIntegral hn P hg μ I →
    ∀ ψ : UnitaryAdditiveCharacter F,
      Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
        (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) ≤ 1

/-- The upper bound from Kazhdan–Patterson, Corollary II.2.6(b),
for the double cover of `GL₂` over dyadic local fields of characteristic zero. -/
def KPQuadraticExceptionalWhittakerUpperBoundStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (_h₂ : LocalField.residueNormalizedAbsoluteValue F (2 : F) ≠ 1)
    (hζ : (primitiveRoots 2 F).Nonempty) (hn : ((2 : ℕ) : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity 2 F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (1 + 1) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (1 + 1) F))
      (ψ : (typeASteinbergProjection (1 + 1) F).ker →* rootsOfUnity 2 F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity 2 F) : a ^ 2 = 1 :=
      Subtype.ext ((mem_rootsOfUnity 2 (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ 2 hn hA H c
    ∀ hσ, KPQuadraticExceptionalWhittakerUpperBoundAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
