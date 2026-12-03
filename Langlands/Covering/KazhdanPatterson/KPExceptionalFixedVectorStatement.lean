import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement

/-! # The unramified exceptional representation has a spherical vector -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-- The actual longest-element image at an unramified normalized exceptional character
    has a nonzero fixed vector for the normalized integral lift. -/
def KPExceptionalFixedVectorAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    IsKPNormalizedIntegralSplitData σ D hn →
    ∀ P : KPPrincipalSeriesCharacter σ D ε,
      IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
      IsKPUnramifiedCentralCharacter σ H c hA hσ P.centralCharacter →
      IsKPNormalizedCentralCharacter σ D P.centralCharacter →
      ∀ (g : σ.Extension) (hg : projection σ g = GeneralLinear.permutation r F Fin.revPerm),
        g ∈ D.lift.range →
        letI := D.topology
        let U := kpIntertwiningSubgroup σ D hn g
        letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
        let Q := P.weylTwist hg
        ∀ (μ : Measure U), μ.IsHaarMeasure →
          ∀ I : KPPrincipalSeriesIntertwiner hn P Q, HasKPIntertwiningIntegral hn P hg μ I →
            let E := kpPrincipalSeriesIntertwinerImage hn I
            fixedVectors E.obj.representation D.lift.range ≠ ⊥

/-- Kazhdan–Patterson, Theorem I.2.9(f), with the unramified hypothesis of the
    spherical-vector formula invoked in its proof. -/
def KPExceptionalFixedVectorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) → 0 < r →
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalFixedVectorAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
