import Langlands.Representation.RealReductive.CompactCartanBottomModel
import Langlands.Representation.RealReductive.CompactCartanTranslationFactor
import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup

/-! # Limits as downward translations of regular discrete series -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean
open scoped TensorProduct Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ ν : t →ₗ[ℝ] ℂ} {π δ : HilbertRepresentation.{v,w} G}

/-- A module equivalent to the translated module realizes the entire tensoring image. -/
theorem GKModule.isTensoringImage_of_equivalent_translation (X E Y : GKModule.{u,v,w} R)
    (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType)
    (h : Y.IsEquivalent (X.translation E χ hI)) :
    IsTensoringImage Y.compactAction Y.lieAction X.compactAction X.lieAction
      E.compactAction E.lieAction χ := by
  obtain ⟨e, he⟩ := h
  let S := generalizedEigenspace (tensorLieAction X.lieAction E.lieAction) χ
  let f : Y.Space ≃ₗ[ℂ] S := e
  refine ⟨S.subtype.comp f.toLinearMap, Subtype.val_injective.comp f.injective,
    fun k x => congrArg Subtype.val (he.1 k x), fun Z x => congrArg Subtype.val (he.2 Z x), ?_⟩
  change (S.subtype.comp f.toLinearMap).range = S
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr f.surjective, Submodule.map_top,
    Submodule.range_subtype]

namespace RealReductiveGroup

/-- The negative of a dominant integral weight occurs as the bottom weight
of a finite irreducible Hilbert representation. -/
theorem exists_hilbertBottomFactor [ConnectedSpace G] (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hd : R.IsDominant t Δ μ) (hi : R.IsAnalyticallyIntegral t μ) :
    ∃ F : HilbertRepresentation.{v,w} G, R.IsHilbertBottomFactor Δ (-μ) F := by
  have hp := R.isPositiveSystem_neg_image ht hΔ
  have hd' : R.IsDominant t (Neg.neg '' Δ) (-μ) := by
    rintro _ ⟨α, hα, rfl⟩
    simpa only [rootPairing, R.corootVector_neg ht.2, LinearMap.neg_apply, map_neg, neg_neg]
      using hd α hα
  have hi' : R.IsAnalyticallyIntegral t (-μ) := (R.analyticallyIntegralForms t).neg_mem hi
  obtain ⟨X, ⟨hfd, hirr, -⟩, ⟨x, hx, hw, hc⟩, -⟩ :=
    R.exists_compactCartanTranslationFactor ht hp hd' hi'
  obtain ⟨hw', hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hw
  have hb : R.IsCompactCartanBottomVector Δ (-μ) X.lieAction x :=
    ⟨hx, R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ hw'
      (fun α hα => hk (-α) ⟨α, hα, rfl⟩) hc⟩
  obtain ⟨F, hF, -⟩ := exists_hilbertBottomFactor_of_irreducible.{u,v,max u v,w}
    R.isInnerType_of_connectedSpace ht hΔ hirr hb
  exact ⟨F, hF⟩

/-- The canonical module of `δ` is the full block at `lam` after tensoring
`π` by an irreducible factor of lowest weight `-μ`. -/
def IsDownwardTranslation (R : RealReductiveGroup A G) [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (lam μ : t →ₗ[ℝ] ℂ)
    (π δ : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ F : HilbertRepresentation.{v,w} G, R.IsHilbertBottomFactor Δ (-μ) F ∧
    (hilbertGKModule R δ).IsEquivalent ((hilbertGKModule R π).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace)

variable [ConnectedSpace G]

theorem exists_admissible_downwardTranslation (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (lam : t →ₗ[ℝ] ℂ) (hd : R.IsDominant t Δ μ)
    (hi : R.IsAnalyticallyIntegral t μ) (hadm : IsAdmissibleLC π.action R.maximalCompact) :
    ∃ δ : HilbertRepresentation.{v,w} G, IsAdmissibleLC δ.action R.maximalCompact ∧
      R.IsDownwardTranslation ht hΔ lam μ π δ := by
  obtain ⟨F, hF⟩ := exists_hilbertBottomFactor.{u,v,w} ht hΔ hd hi
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨δ, ha, he⟩ := GKModule.exists_admissibleHilbertModel_translation π F hadm
    R.isInnerType_of_connectedSpace (R.compactCartanCentralCharacter ht hΔ lam)
  exact ⟨δ, ha, F, hF, he.symm⟩

set_option maxHeartbeats 900000 in
/-- With a fixed dominant chamber, the limit condition is equivalent to downward
translation from a discrete series with regular parameter in that chamber. -/
theorem isLimitOfDiscreteSeries_iff_downwardTranslation (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hd : R.IsDominant t Δ lam) :
    R.IsLimitOfDiscreteSeries t lam Δ δ ↔
      ∃ ν : t →ₗ[ℝ] ℂ, R.IsAnalyticallyIntegral t ν ∧ R.IsDominant t Δ ν ∧
      ∃ (_ : MeasurableSpace R.zeroGroup) (_ : BorelSpace R.zeroGroup) (m : Measure R.zeroGroup)
        (π : HilbertRepresentation.{v,w} G), R.IsDiscreteSeriesOfParameter t (lam + ν) m π ∧
        R.IsDownwardTranslation ht hΔ lam ν π δ := by
  constructor
  · rintro ⟨-, -, -, -, ν, hi, hdν, -, ms, bs, m, π, hπ, F, hfd, hirr,
      χ, hχ, ρδ, dδ, ρπ, dπ, ρF, dF, hcδ, hcπ, hcF, ⟨f, hf, hw, hk⟩, hT⟩
    have hδ' := isHarishChandraModuleOf_harishChandra R δ.toFrechet
    have hπ' := isHarishChandraModuleOf_harishChandra R π.toFrechet
    have hF' := isHarishChandraModuleOf_harishChandra R F.toFrechet
    rw [hcδ.compactAction_eq hδ', hcδ.lieAction_eq hδ', hcπ.compactAction_eq hπ',
      hcπ.lieAction_eq hπ', hcF.compactAction_eq hF', hcF.lieAction_eq hF',
      (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter ht hΔ lam χ).mp hχ]
      at hT
    rw [hcF.lieAction_eq hF'] at hw hk
    have hw' : f ∈ R.compactCartanWeightSpace (hilbertGKModule R F).lieAction (-ν) :=
      (R.mem_compactCartanWeightSpace (d := (hilbertGKModule R F).lieAction) (η := -ν)).mpr hw
    refine ⟨ν, hi, hdν, ms, bs, m, π, hπ, F, ⟨hfd, hirr, f, hf, ?_⟩,
      GKModule.isEquivalent_translation_of_tensoringImage (hilbertGKModule R π)
        (hilbertGKModule R F) (hilbertGKModule R δ) _ _ hT⟩
    exact R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hΔ hw' hk
      (finiteDimensionalCyclicLieSubmodule_eq_top hirr hF' hf)
  · rintro ⟨ν, hi, hdν, ms, bs, m, π, hπ, F, ⟨hfd, hirr, f, hf⟩, he⟩
    have hr := hπ.2.2.1
    have hint := R.isAnalyticallyIntegral_sub_rho_of_regular_shift ht hΔ hd hdν hi hr hπ.2.1
    have hw : f ∈ R.compactCartanWeightSpace (hilbertGKModule R F).lieAction (-ν) :=
      hf.2.2.symm ▸ Submodule.mem_span_singleton_self f
    exact ⟨ht, ⟨Δ, hΔ, hd, hint⟩, hΔ, hd, ν, hi, hdν, hr, ms, bs, m, π, hπ, F, hfd, hirr,
      _, R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter ht hΔ lam,
      _, _, _, _, _, _, isHarishChandraModuleOf_harishChandra R δ.toFrechet,
      isHarishChandraModuleOf_harishChandra R π.toFrechet,
      isHarishChandraModuleOf_harishChandra R F.toFrechet,
      ⟨f, hf.1, R.mem_compactCartanWeightSpace.mp hw, hf.negative_root_apply hΔ⟩,
      GKModule.isTensoringImage_of_equivalent_translation (hilbertGKModule R π)
        (hilbertGKModule R F) (hilbertGKModule R δ) _ _ he⟩

end RealReductiveGroup
end Langlands.RealReductive
