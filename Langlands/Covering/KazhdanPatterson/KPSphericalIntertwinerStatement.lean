import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionStatement

/-! # The standard genuine intertwiner on the spherical line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversions)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-- The factor on the normalized spherical vector, with the Haar mass `m` of the
    valuation ring in every positive root coordinate. -/
def kpSphericalIntertwiningScalar
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} (π : Fˣ) (m : ℝ) (w : Equiv.Perm (Fin r)) (χ : Fin r → Fin r → Fˣ →* ℂˣ) : ℂ :=
  ∏ ij ∈ permutationInversions r w,
    (m : ℂ) * (kpInverseTateFactor π (kpAbsoluteValueCharacter F * χ ij.1 ij.2) /
      kpInverseTateFactor π (χ ij.1 ij.2))

/-- The convergent spherical-vector formula for a fixed cocycle and torus restriction. -/
def KPSphericalIntertwinerAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    IsKPNormalizedIntegralSplitData σ D hn →
    ∀ P : KPPrincipalSeriesCharacter σ D ε,
      P.IsCanonicalTame σ D c →
      IsKPUnramifiedCentralCharacter σ H c hA hσ P.centralCharacter →
      IsKPNormalizedCentralCharacter σ D P.centralCharacter →
      ∀ (w : Equiv.Perm (Fin r)) (g : σ.Extension)
        (hg : projection σ g = GeneralLinear.permutation r F w),
        g ∈ D.lift.range →
        ∀ π : Fˣ, FML.ord F (π : F) = 1 →
        let χ := kpRootPowerCharacter σ H c n hA hσ P.centralCharacter
        (∀ ij ∈ permutationInversions r w, ‖(χ ij.1 ij.2 π : ℂ)‖ < 1) →
        letI := D.topology
        letI : MeasurableSpace F := borel F
        ∀ (μF : Measure F), μF.IsAddHaarMeasure →
          ∀ μ, IsKPIntertwiningHaarMeasure σ D hn μF w g μ →
          let Q := P.weylTwist hg
          let X₀ := fixedVectors (P.principalSeries hn).obj.representation D.lift.range
          let Y₀ := fixedVectors (Q.principalSeries hn).obj.representation D.lift.range
          Q.IsCanonicalTame σ D c ∧
          (∃! v : X₀, P.scalarValue hn v.val 1 = 1) ∧
          (∃! v : Y₀, Q.scalarValue hn v.val 1 = 1) ∧
          ∀ I : KPPrincipalSeriesIntertwiner hn P Q, HasKPIntertwiningIntegral hn P hg μ I →
            ∀ (v : X₀) (v' : Y₀), P.scalarValue hn v.val 1 = 1 → Q.scalarValue hn v'.val 1 = 1 →
              I v.val = kpSphericalIntertwiningScalar π (μF (FML.ringOfIntegers F : Set F)).toReal w χ • v'.val

/-- Kazhdan–Patterson, Proposition I.2.4. At a tame unramified normalized central
    character, the integral is evaluated on the canonical normalized spherical vector
    in its convergence chamber for the integral lift of the permutation matrix. -/
def KPSphericalIntertwinerStatement : Prop :=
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
    ∀ hσ, KPSphericalIntertwinerAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
