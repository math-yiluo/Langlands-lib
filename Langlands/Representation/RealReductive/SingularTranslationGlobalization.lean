import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.UnitaryTensoringImage

/-! # From a singular translation image to a unitary limit of discrete series -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

section Translation

variable {V F : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {ρV : Representation ℂ R.maximalCompact V} {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρF : Representation ℂ R.maximalCompact F} {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}

/-- The generalized central eigenspace of the tensor product is an irreducible
Harish-Chandra module admitting a positive invariant Hermitian form. -/
def HasIrreducibleUnitarizableTranslation (hR : R.IsInnerType) (hV : R.IsGKModule ρV dV)
    (hF : R.IsGKModule ρF dF) (χ : R.envelopingCenter → ℂ) : Prop :=
  let htensor := isGKModule_tensor (harishChandraPair_isCompatible R) hV hF
  let ρ := (generalizedEigenspaceSubrepresentation R χ hR htensor).toRepresentation
  let d := generalizedEigenspaceLieAction R (d := tensorLieAction dV dF) χ
  IsIrreducibleGKModule ρ d ∧ R.harishChandraPair.IsUnitarizable ρ d

/-- The tensoring image of a translation by a finite-dimensional factor has an
irreducible unitary Hilbert model when its restricted actions are irreducible and unitarizable. -/
theorem exists_unitaryHilbertTensoringImage_of_translation [FiniteDimensional ℂ F]
    {hR : R.IsInnerType} {hV : R.IsGKModule ρV dV} {hF : R.IsGKModule ρF dF}
    {χ : R.envelopingCenter → ℂ} (hadm : IsAdmissibleGKModule ρV)
    (htrans : R.HasIrreducibleUnitarizableTranslation hR hV hF χ) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsIrreducible ∧ δ.IsUnitary ∧
      IsTensoringImage (harishChandraKAction R δ.toFrechet) (harishChandraLieAction R δ.toFrechet)
        ρV dV ρF dF χ := by
  let htensor := isGKModule_tensor (harishChandraPair_isCompatible R) hV hF
  have hadmTensor := isAdmissibleGKModule_tensor hadm hF.2.1
  exact R.exists_unitaryHilbertTensoringImage
    (isGKModule_generalizedEigenspace R χ hR htensor)
    (isAdmissibleGKModule_generalizedEigenspace R χ hR htensor hadmTensor)
    htrans.1 htrans.2 (isTensoringImage_generalizedEigenspace R χ hR htensor)

end Translation

/-- For a connected group with a compact Cartan, the discrete-series seed and the
irreducible unitarizable translation by the factor of lowest weight `-2ρ`
give the required unitary limit. -/
theorem exists_unitaryLimitOfDiscreteSeries_of_two_rho [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ}
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (hdom : R.IsDominant 𝔱 Δ lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) [MeasurableSpace R.zeroGroup]
    [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} {π F : HilbertRepresentation.{v, w} G}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 (lam + 2 • rho Δ) μ π)
    (hFfin : FiniteDimensional ℂ F.Space) (hFirr : F.IsIrreducible)
    {ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
    {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (hlow : ∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
      (∀ X : 𝔱, dF ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) f = (-((2 • rho Δ) X)) • f) ∧
      ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {χ : R.envelopingCenter → ℂ}
    (hχ : R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ)
    (htrans : R.HasIrreducibleUnitarizableTranslation R.isInnerType_of_connectedSpace
      (isGKModule_harishChandra R π.toFrechet) hF.2.2 χ) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsIrreducible ∧ δ.IsUnitary ∧
      R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ := by
  let : FiniteDimensional ℂ F.toFrechet.Space := hFfin
  have hunit : π.IsUnitary := fun g x y =>
    hπ.2.2.2.2.2.1.1 ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan h𝔱).ge trivial⟩ x y
  have hadmFull : IsAdmissibleGKModule (π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) :=
    R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hunit
  let j : (harishChandraKAction R π.toFrechet).IntertwiningMap
      (π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype) :=
    (harishChandraSpace R π.toFrechet).subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl
  have hadm := hadmFull.of_injective j Subtype.val_injective
  obtain ⟨δ, hδ, hδU, hT⟩ := R.exists_unitaryHilbertTensoringImage_of_translation hadm htrans
  refine ⟨δ, hδ, hδU, h𝔱, ⟨Δ, hΔ, hdom, hint⟩, hΔ, hdom,
    2 • rho Δ, R.isAnalyticallyIntegral_two_rho h𝔱 hΔ, ?_, hπ.2.2.1,
    inferInstance, inferInstance, μ, π, hπ, F, hFfin, hFirr, χ, hχ,
    _, _, _, _, ρF, dF, isHarishChandraModuleOf_harishChandra R δ.toFrechet,
    isHarishChandraModuleOf_harishChandra R π.toFrechet, hF, hlow, hT⟩
  exact fun α hα => (R.isStrictlyDominant_two_rho h𝔱 hΔ α hα).le

end Langlands.RealReductive.RealReductiveGroup
