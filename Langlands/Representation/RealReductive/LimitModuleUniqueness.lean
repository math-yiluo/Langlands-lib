import Langlands.Representation.RealReductive.RegularLimitEquivalence
import Langlands.Representation.RealReductive.LimitTranslationComposition

/-! # Comparing two limits through a common regular parameter -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped TensorProduct Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ ν : t →ₗ[ℝ] ℂ} {δ π σ E F : HilbertRepresentation.{v,w} G}
set_option maxHeartbeats 1500000

/-- The flip intertwines the compact and Lie algebra actions. -/
theorem GKModule.isEquivalent_tensor_comm (X : GKModule.{u,v,i} R) (Y : GKModule.{u,v,s} R) :
    (X.tensor Y).IsEquivalent (Y.tensor X) := by
  let a := TensorProduct.comm ℂ X.Space Y.Space
  refine ⟨a, fun k => ?_, fun Z => ?_⟩
  · have h : a.toLinearMap.comp ((X.tensor Y).compactAction k) =
        ((Y.tensor X).compactAction k).comp a.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      rfl
    exact LinearMap.congr_fun h
  · have h : a.toLinearMap.comp ((X.tensor Y).lieAction Z) =
        ((Y.tensor X).lieAction Z).comp a.toLinearMap := by
      apply TensorProduct.ext'
      intro x y
      change a (tensorLieAction X.lieAction Y.lieAction Z (x ⊗ₜ[ℂ] y)) =
        tensorLieAction Y.lieAction X.lieAction Z (a (x ⊗ₜ[ℂ] y))
      simp only [a, tensorLieAction_tmul, TensorProduct.comm_tmul, map_add, add_comm]
    exact LinearMap.congr_fun h

namespace RealReductiveGroup
variable {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ}

/-- A choice of dominant integral shift and finite factor realizing a limit
by translation of a regular limit in the same closed chamber. -/
def IsLimitTranslationData (R : RealReductiveGroup A G) [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (lam μ : t →ₗ[ℝ] ℂ)
    (δ F : HilbertRepresentation.{v,w} G) : Prop :=
  R.IsAnalyticallyIntegral t μ ∧ R.IsDominant t Δ μ ∧ R.IsRegularParameter t (lam + μ) ∧
    R.IsHilbertBottomFactor Δ (-μ) F ∧ ∃ π : HilbertRepresentation.{v,w} G,
      R.IsLimitOfDiscreteSeries t (lam + μ) Δ π ∧
      (hilbertGKModule R δ).IsEquivalent ((hilbertGKModule R π).translation (hilbertGKModule R F)
        (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace)

variable [ConnectedSpace G]

theorem IsLimitOfDiscreteSeries.exists_translationData (h : R.IsLimitOfDiscreteSeries t lam Δ δ) :
    ∃ μ F, R.IsLimitTranslationData h.1 h.2.2.1 lam μ δ F := by
  have hd := h.2.2.2.1
  obtain ⟨μ,hi,hdμ,ms,bs,m,π,hπ,F,hF,he⟩ :=
    (isLimitOfDiscreteSeries_iff_downwardTranslation h.1 h.2.2.1 hd).mp h
  let := ms
  let := bs
  have hd' : R.IsDominant t Δ (lam + μ) := fun α hα => add_nonneg (hd α hα) (hdμ α hα)
  exact ⟨μ,F,hi,hdμ,hπ.2.2.1,hF,π,hπ.isLimitOfDiscreteSeries h.2.2.1 hd',he⟩

/-- Insert one more dominant shift above the regular source. The final block
can be computed with the entire tensor product of the two factors. -/
theorem IsLimitTranslationData.equivalent_tensor_of_higher
    (h : R.IsLimitTranslationData ht hΔ lam μ δ F)
    (hd : R.IsDominant t Δ lam) (him : ∀ x, (lam x).re = 0)
    (hiν : R.IsAnalyticallyIntegral t ν) (hdν : R.IsDominant t Δ ν)
    (hE : R.IsHilbertBottomFactor Δ (-ν) E)
    (hσ : R.IsLimitOfDiscreteSeries t (lam + μ + ν) Δ σ)
    (hχ : HasSpecifiedInfinitesimalCharacter R (hilbertGKModule R σ).lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + μ + ν))) :
    (hilbertGKModule R δ).IsEquivalent ((hilbertGKModule R σ).translation
      ((hilbertGKModule R E).tensor (hilbertGKModule R F)) (R.compactCartanCentralCharacter ht hΔ lam)
      R.isInnerType_of_connectedSpace) := by
  obtain ⟨_,hdμ,hr,hF,π,hπ,he⟩ := h
  let X := hilbertGKModule R σ
  let Y := hilbertGKModule R E
  let Z := hilbertGKModule R F
  let χ := R.compactCartanCentralCharacter ht hΔ lam
  have hI := R.isInnerType_of_connectedSpace
  let : FiniteDimensional ℂ E.Space := hE.1
  let : FiniteDimensional ℂ F.Space := hF.1
  let : FiniteDimensional ℂ Y.Space := (R.finiteDimensionalHarishChandraEquiv E).symm.finiteDimensional
  let : FiniteDimensional ℂ Z.Space := (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  have ha := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hσ
  have hX : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf ha
    (isHarishChandraModuleOf_harishChandra R σ.toFrechet)
  obtain ⟨τ,_,hτ⟩ := GKModule.exists_admissibleHilbertModel_translation σ E ha hI
    (R.compactCartanCentralCharacter ht hΔ (lam + μ))
  have htau : R.IsDownwardTranslation ht hΔ (lam + μ) ν σ τ := ⟨E,hE,hτ.symm⟩
  have hd' : R.IsDominant t Δ (lam + μ) := fun α hα => add_nonneg (hd α hα) (hdμ α hα)
  have hp := R.hasUniqueLimitModule_of_regular Δ hr π τ hπ (htau.isLimitOfDiscreteSeries hσ hd' hdν hiν)
  refine he.trans (((hp.trans hτ.symm).translation (GKModule.isEquivalent_refl Z) χ hI).trans ?_)
  obtain ⟨_,_,e,he'⟩ := hE
  obtain ⟨_,_,f,hf⟩ := hF
  refine (X.translation_translation_equivalent Y Z hI hX ht hΔ him hd hχ he'.2.1 hf.2.1).trans ?_
  exact (X.isEquivalent_tensor_assoc Y Z).generalizedCentralBlock χ hI

/-- Uniqueness of the Harish-Chandra module at a fixed Cartan, parameter
and chamber, including singular parameters. -/
theorem hasUniqueLimitModule (R : RealReductiveGroup A G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (lam : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ)) : R.HasUniqueLimitModule.{u,v,w} t lam Δ := by
  intro δ π hδ hπ
  have ht := hδ.1
  have hΔ := hδ.2.2.1
  have hd := hδ.2.2.2.1
  obtain ⟨μ,F,hF⟩ := hδ.exists_translationData
  obtain ⟨ν,E,hE⟩ := hπ.exists_translationData
  have hdμ := hF.2.1
  have hdν := hE.2.1
  have hr := hF.2.2.1
  have hd' : R.IsDominant t Δ (lam + μ) := fun α hα => add_nonneg (hd α hα) (hdμ α hα)
  have hstr : R.IsStrictlyDominant t Δ (lam + μ) := fun α hα =>
    lt_of_le_of_ne (hd' α hα) (hr α (IsPositiveSystem.isRoot R t hΔ hα)).symm
  have hreg := R.regular_shift_of_isDominant ht hΔ hdν hstr
  rw [add_comm ν] at hreg
  have hi := R.isAnalyticallyIntegral_sub_rho_of_regular_shift ht hΔ hd hdμ hF.1 hr
    hF.2.2.2.2.choose_spec.1.2.1
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi
  have hi' : R.IsAnalyticallyIntegral t (lam + μ + ν - rho Δ) := by
    rw [show lam + μ + ν - rho Δ = lam - rho Δ + μ + ν by abel]
    exact (R.analyticallyIntegralForms t).add_mem ((R.analyticallyIntegralForms t).add_mem hi hF.1) hE.1
  have hd'' : R.IsDominant t Δ (lam + μ + ν) := fun α hα => add_nonneg (hd' α hα) (hdν α hα)
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  obtain ⟨σ,hσ⟩ := R.fullSliceRegularParameterExistence_of_discreteSeriesParametrization
    R.isInnerType_of_connectedSpace (discreteSeriesParametrization.{u,v,w} R) inferInstance
    (R.zeroGroup_eq_top_of_isCompactCartan ht) Measure.haar inferInstance t (lam + μ + ν) ht
    ⟨Δ,hΔ,hd'',hi'⟩ hreg.1
  have hχ := R.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter ht hΔ hσ hreg.2
  have hs := hσ.isLimitOfDiscreteSeries hΔ hd''
  have h₁ := hF.equivalent_tensor_of_higher hd him hE.1 hdν hE.2.2.2.1 hs hχ
  rw [add_right_comm lam μ ν] at hs hχ
  have h₂ := hE.equivalent_tensor_of_higher hd him hF.1 hdμ hF.2.2.2.1 hs hχ
  exact h₁.trans (((GKModule.isEquivalent_refl (hilbertGKModule R σ)).translation
    ((hilbertGKModule R E).isEquivalent_tensor_comm (hilbertGKModule R F))
    (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace).trans h₂.symm)

end RealReductiveGroup
end Langlands.RealReductive
