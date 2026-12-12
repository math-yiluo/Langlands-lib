import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.HarishChandraTranslationHilbertModel
import Langlands.Representation.RealReductive.SingularTranslationGlobalization

/-! # Admissible Hilbert limits from singular translation -/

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

/-- An admissible Hilbert representation realizes the full tensoring image
via its canonical Harish-Chandra module. -/
def IsAdmissibleHilbertTensoringImage (π F δ : HilbertRepresentation.{v, w} G)
    (χ : R.envelopingCenter → ℂ) : Prop :=
  IsAdmissibleLC δ.action R.maximalCompact ∧
    IsTensoringImage (harishChandraKAction R δ.toFrechet) (harishChandraLieAction R δ.toFrechet)
      (harishChandraKAction R π.toFrechet) (harishChandraLieAction R π.toFrechet)
      (harishChandraKAction R F.toFrechet) (harishChandraLieAction R F.toFrechet) χ

/-- The full generalized central eigenspace of the Harish-Chandra tensor product
has an admissible Hilbert model realizing the tensoring image. -/
theorem exists_admissibleHilbertTensoringImage (π F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hR : R.IsInnerType) (χ : R.envelopingCenter → ℂ) :
    ∃ δ : HilbertRepresentation.{v, w} G, R.IsAdmissibleHilbertTensoringImage π F δ χ := by
  obtain ⟨δ, hadmδ, hEq⟩ := GKModule.exists_admissibleHilbertModel_translation π F hadm hR χ
  obtain ⟨e, he⟩ := hEq.symm
  let S := generalizedEigenspace
    (tensorLieAction (harishChandraLieAction R π.toFrechet)
      (harishChandraLieAction R F.toFrechet)) χ
  let eS : harishChandraSpace R δ.toFrechet ≃ₗ[ℂ] S := e
  refine ⟨δ, hadmδ, S.subtype.comp eS.toLinearMap, Subtype.val_injective.comp eS.injective,
    fun k x => congrArg Subtype.val (he.1 k x), fun Z x => congrArg Subtype.val (he.2 Z x), ?_⟩
  change (S.subtype.comp eS.toLinearMap).range = S
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr eS.surjective, Submodule.map_top,
    Submodule.range_subtype]

/-- The discrete-series seed and the finite-dimensional factor of lowest weight
`-2ρ` give an admissible Hilbert limit of discrete series. -/
theorem exists_admissibleLimitOfDiscreteSeries_of_two_rho [ConnectedSpace G]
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
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ) :
    ∃ δ : HilbertRepresentation.{v, w} G, IsAdmissibleLC δ.action R.maximalCompact ∧
      R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ := by
  let : FiniteDimensional ℂ F.Space := hFfin
  have hunit : π.IsUnitary := fun g =>
    hπ.2.2.2.2.2.1.1 ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan h𝔱).ge trivial⟩
  have hadm : IsAdmissibleLC π.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hunit
  let hFcan := isHarishChandraModuleOf_harishChandra R F.toFrechet
  rw [hF.lieAction_eq hFcan] at hlow
  obtain ⟨δ, hadmδ, hT⟩ :=
    R.exists_admissibleHilbertTensoringImage π F hadm R.isInnerType_of_connectedSpace χ
  refine ⟨δ, hadmδ, h𝔱, ⟨Δ, hΔ, hdom, hint⟩, hΔ, hdom,
    2 • rho Δ, R.isAnalyticallyIntegral_two_rho h𝔱 hΔ, ?_, hπ.2.2.1,
    inferInstance, inferInstance, μ, π, hπ, F, hFfin, hFirr, χ, hχ,
    _, _, _, _, _, _, isHarishChandraModuleOf_harishChandra R δ.toFrechet,
    isHarishChandraModuleOf_harishChandra R π.toFrechet, hFcan, hlow, hT⟩
  exact fun α hα => (R.isStrictlyDominant_two_rho h𝔱 hΔ α hα).le

end Langlands.RealReductive.RealReductiveGroup
