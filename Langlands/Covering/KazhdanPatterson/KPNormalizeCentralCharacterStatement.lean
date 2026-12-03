import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalence

/-! # Normalizing an unramified genuine torus character by a determinant twist -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "Zt" => Subgroup.center (leviPreimage (BlockShape.singletons r) σ)

/-- The determinant twist on the center of the actual covered torus. -/
def kpTorusCentralDeterminantCharacter (χ : Fˣ →* ℂˣ) : Zt →* ℂˣ :=
  kpDeterminantCharacter ((projection σ).comp
    ((leviPreimage (BlockShape.singletons r) σ).subtype.comp (Zt).subtype)) χ

/-- Unitarity of a covered-torus central character on the ambient center. -/
def IsKPUnitaryOnAmbientCenter (ω : Zt →* ℂˣ) : Prop :=
  ∀ z : Zt, z.val.val ∈ Subgroup.center σ.Extension → ‖(ω z : ℂ)‖ = 1

/-- The determinant twist can make an unramified genuine central character
    both trivial on the integral center and unitary on the ambient center. -/
def KPNormalizeCentralCharacterAtCover
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  IsKPNormalizedIntegralSplitData σ D hn →
  letI := D.topology
  ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Zt →* ℂˣ),
    Continuous ω →
    (∀ a, ω ⟨leviCoefficientInclusion σ (BlockShape.singletons r) a,
      leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩ = ε.val a) →
    IsKPUnramifiedCentralCharacter σ H c hA hσ ω →
    ∃ χ : Fˣ →* ℂˣ, Continuous χ ∧
      let ωχ := ω * kpTorusCentralDeterminantCharacter σ χ
      IsKPNormalizedCentralCharacter σ D ωχ ∧ IsKPUnitaryOnAmbientCenter σ ωχ

/-- Kazhdan–Patterson, Lemma I.1.1 and Corollary I.1.2, on the concrete
    parameter `c` cover in the tame case. -/
def KPNormalizeCentralCharacterStatement : Prop :=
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
    ∀ (D : LocalSplitData (projection σ)) hσ, KPNormalizeCentralCharacterAtCover σ D hn H c hA hσ

end Langlands.KazhdanPatterson
