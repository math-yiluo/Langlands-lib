import Langlands.Representation.RealReductive.CompactCartanUpwardVerma
import Langlands.Representation.RealReductive.CompactCartanTranslationFactor
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.ZuckermanTensorIdentity
import Langlands.Representation.RealReductive.CentralSplittingBlock
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness

/-! # Upward translations on Zuckerman cohomology -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean RealReductiveGroup

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "W" => 𝔱 →ₗ[ℝ] ℂ

/-- The two actions on the cohomology of an opposite-chamber Verma module. -/
abbrev lowestVermaGKModule (Δ : Set W) (X₀ : 𝔱) (lam : W)
    (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ) : GKModule.{u,v,max u v} R :=
  gkModule (R.compactCartanLowestVermaAction Δ X₀ lam) t q

variable (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)
  (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
  {lam μ : 𝔱 →ₗ[ℝ] ℂ} (hpos : Δ = R.positiveRootsOfForm 𝔱 lam)
  (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))

set_option maxHeartbeats 600000 in
include hX₀ hΔX₀ hpos hint in
/-- The generalized central block after tensoring agrees with cohomology
at the shifted parameter, in all degrees. -/
theorem translation_lowestVermaGKModule [ConnectedSpace G]
    (hμ : R.IsAnalyticallyIntegral 𝔱 μ)
    {F : GKModule.{u,v,w} R} [FiniteDimensional ℂ F.Space] {f : F.Space}
    (hf : R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f) :
    ((lowestVermaGKModule R Δ X₀ lam t q).translation F
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) hI).IsEquivalent
        (lowestVermaGKModule R Δ X₀ (lam + μ) t q) := by
  have h := R.hasCentralLieSplitting_compactCartanLowestVerma_tensor hI h𝔱 hΔ hX₀ hΔX₀
    (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho h𝔱 hΔ hint) hpos
    (R.re_eq_zero_of_isAnalyticallyIntegral h𝔱 hμ) hf
  have hs := hasCentralSplitting_gkModule t q hI h
  have he := isEquivalent_tensor_gkModule (R.compactCartanLowestVermaAction Δ X₀ lam) F t q
  exact (he.generalizedCentralBlock (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) hI).trans
    (hs.isEquivalent_generalizedCentralBlock hI
      (lowestVermaModule_central R t q hI h𝔱 hΔ hX₀ hΔX₀ (lam + μ)))

include hX₀ hΔX₀ hpos hint in
/-- A dominant integral shift admits a finite irreducible factor realizing
the translation on the cohomology of the lowest Verma module. -/
theorem exists_translation_lowestVermaGKModule [ConnectedSpace G]
    (hdom : R.IsDominant 𝔱 Δ μ) (hμ : R.IsAnalyticallyIntegral 𝔱 μ) :
    ∃ F : GKModule.{u,v,max u v} R, R.IsCompactCartanTranslationFactor Δ μ F ∧
      ((lowestVermaGKModule R Δ X₀ lam t q).translation F
        (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) hI).IsEquivalent
          (lowestVermaGKModule R Δ X₀ (lam + μ) t q) := by
  obtain ⟨F, hF, ⟨x, hx⟩, _⟩ := R.exists_compactCartanTranslationFactor h𝔱 hΔ hdom hμ
  let := hF.1
  exact ⟨F, hF, translation_lowestVermaGKModule R t q hI h𝔱 hΔ hX₀ hΔX₀ hpos hint hμ
    (F := F) (f := x) hx⟩

end Langlands.RealReductive.Zuckerman
