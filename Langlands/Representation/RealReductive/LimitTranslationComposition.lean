import Langlands.Representation.RealReductive.LimitDownwardTranslation
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentralCharacter
import Langlands.Representation.RealReductive.CompactCartanImaginaryParameter
import Langlands.Representation.RealReductive.NondegenerateLimitRealization
import Langlands.Representation.RealReductive.ConnectedLimitInductionReductionProof
import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitIrreducibleProof
import Langlands.Representation.RealReductive.ConnectedIrreducibleLimitCoefficientsProof
import Langlands.Representation.RealReductive.ConnectedBifiniteDiscreteSeriesInductionProof

/-! # Downward translation through a limit of discrete series -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ ν : t →ₗ[ℝ] ℂ} {π σ δ F : HilbertRepresentation.{v,w} G}

/-- A unitary irreducible limit identified with the translation of `π` by
the specified factor `F` to the infinitesimal character of `lam`. -/
def IsUnitaryTranslatedLimit (R : RealReductiveGroup A G) [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ) (lam : t →ₗ[ℝ] ℂ)
    (π F δ : HilbertRepresentation.{v,w} G) : Prop :=
  δ.IsUnitary ∧ δ.IsIrreducible ∧ R.IsLimitOfDiscreteSeries t lam Δ δ ∧
    (hilbertGKModule R δ).IsEquivalent ((hilbertGKModule R π).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter ht hΔ lam) R.isInnerType_of_connectedSpace)

variable [ConnectedSpace G] {ht : R.IsCompactCartan t} {hΔ : R.IsPositiveSystem t Δ}

set_option maxHeartbeats 800000 in
/-- Composition in a fixed closed chamber. The intermediate parameter may be singular. -/
theorem IsDownwardTranslation.trans (h₁ : R.IsDownwardTranslation ht hΔ (lam + μ) ν π σ)
    (h₂ : R.IsDownwardTranslation ht hΔ lam μ σ δ)
    (him : ∀ x, (lam x).re = 0) (hd : R.IsDominant t Δ lam)
    (ha : IsAdmissibleLC π.action R.maximalCompact)
    (hχ : HasSpecifiedInfinitesimalCharacter R (hilbertGKModule R π).lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + μ + ν))) :
    R.IsDownwardTranslation ht hΔ lam (μ + ν) π δ := by
  obtain ⟨E, ⟨hE, -, e, he⟩, hs⟩ := h₁
  obtain ⟨F, ⟨hF, -, f, hf⟩, hδ⟩ := h₂
  let X := hilbertGKModule R π
  let Y := hilbertGKModule R E
  let Z := hilbertGKModule R F
  let : FiniteDimensional ℂ Y.Space := (R.finiteDimensionalHarishChandraEquiv E).symm.finiteDimensional
  let : FiniteDimensional ℂ Z.Space := (R.finiteDimensionalHarishChandraEquiv F).symm.finiteDimensional
  have hX : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf ha
    (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  have hI := R.isInnerType_of_connectedSpace
  let χ := R.compactCartanCentralCharacter ht hΔ lam
  obtain ⟨hfd, hirr, v, hv⟩ := GKModule.bottomProduct_spec (E := Y) (F := Z) ht hΔ he hf
  obtain ⟨D, hD, heq⟩ := exists_hilbertBottomFactor_of_irreducible.{u,v,w,w} hI ht hΔ hirr hv
  refine ⟨D, by rw [neg_add_rev]; exact hD, ?_⟩
  refine hδ.trans ((hs.translation (GKModule.isEquivalent_refl Z) χ hI).trans ?_)
  refine (X.translation_translation_bottomProduct (E := Y) (F := Z) hI hX ht hΔ him hd hχ he hf).trans ?_
  exact (GKModule.isEquivalent_refl X).translation heq χ hI

set_option maxHeartbeats 800000 in
/-- Translating a limit down by a dominant integral weight again gives a limit
if the target remains in the same closed positive chamber. -/
theorem IsDownwardTranslation.isLimitOfDiscreteSeries
    (h : R.IsDownwardTranslation ht hΔ lam μ σ δ)
    (hσ : R.IsLimitOfDiscreteSeries t (lam + μ) Δ σ)
    (hd : R.IsDominant t Δ lam) (hdμ : R.IsDominant t Δ μ)
    (hiμ : R.IsAnalyticallyIntegral t μ) : R.IsLimitOfDiscreteSeries t lam Δ δ := by
  have hd' := hσ.2.2.2.1
  obtain ⟨ν, hiν, hdν, ms, bs, m, π, hπ, h₁⟩ :=
    (isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd').mp hσ
  let := ms
  let := bs
  have hpos := R.positiveRootsOfForm_add_eq_of_dominant t ht hΔ hd' hdν hπ.2.2.1
  have hχ := hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter ht hΔ hπ hpos
  have hu : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1
    ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan ht).ge trivial⟩
  have ha := R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hu
  have hi : R.IsAnalyticallyIntegral t (μ + ν) := (R.analyticallyIntegralForms t).add_mem hiμ hiν
  have hdom : R.IsDominant t Δ (μ + ν) := fun α hα => add_nonneg (hdμ α hα) (hdν α hα)
  have hπ' : R.IsDiscreteSeriesOfParameter t (lam + (μ + ν)) m π := by rwa [← add_assoc]
  have hint := R.isAnalyticallyIntegral_sub_rho_of_regular_shift ht hΔ hd hdom hi hπ'.2.2.1 hπ'.2.1
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hint
  exact (isLimitOfDiscreteSeries_iff_downwardTranslation ht hΔ hd).mpr
    ⟨μ + ν, hi, hdom, ms, bs, m, π, hπ', h₁.trans h him hd ha hχ⟩

/-- For a nondegenerate target the complete translated block for a given
bottom factor has an irreducible unitary realization with the target data. -/
theorem exists_unitaryTranslatedLimit (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hσ : R.IsLimitOfDiscreteSeries t (lam + μ) Δ σ)
    (hd : R.IsDominant t Δ lam) (hnd : R.IsNondegenerateParameter t lam Δ)
    (hdμ : R.IsDominant t Δ μ) (hiμ : R.IsAnalyticallyIntegral t μ)
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) :
    ∃ δ : HilbertRepresentation.{v,w} G, R.IsUnitaryTranslatedLimit ht hΔ lam σ F δ := by
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨τ, -, he⟩ := GKModule.exists_admissibleHilbertModel_translation σ F
    (R.isAdmissibleLC_of_isLimitOfDiscreteSeries hσ) R.isInnerType_of_connectedSpace
    (R.compactCartanCentralCharacter ht hΔ lam)
  have htau : R.IsDownwardTranslation ht hΔ lam μ σ τ := ⟨F, hF, he.symm⟩
  have hl := htau.isLimitOfDiscreteSeries hσ hd hdμ hiμ
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  obtain ⟨δ, hi, hu, -, heq⟩ := connectedLimitInductionReduction
    connectedNondegenerateLimitIrreducible connectedIrreducibleLimitCoefficients
    connectedBifiniteDiscreteSeriesInduction A G R Measure.haar t lam Δ τ hl hnd
  exact ⟨δ, hu, hi, R.isLimitOfDiscreteSeries_of_hilbertGKModule_equivalent hl heq,
    heq.symm.trans he.symm⟩

end Langlands.RealReductive.RealReductiveGroup
