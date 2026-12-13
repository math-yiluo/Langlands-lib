import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Representation.Archimedean.LpCoefficientUnitarity
import Langlands.Representation.RealReductive.BifiniteCoefficientFunctional
import Langlands.Representation.RealReductive.HarishChandraClosure
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Unitarity from tempered bifinite coefficients when the zero group is full -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.RealReductiveGroup

open CompactCompression
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)
    (π : HilbertRepresentation.{v,w} G)

local notation "X" => hilbertGKModule R π
local notation "ι₀" => hcIncl R π

/-- The coefficient map on the canonical Harish-Chandra module with fixed functional. -/
def harishChandraZeroGroupCoefficient (ℓ : π.Space →L[ℂ] ℂ) : (X).Space →ₗ[ℂ] (R.zeroGroup → ℂ) :=
  (zeroCoefficient π R ℓ).comp (ι₀)

theorem continuous_harishChandraCoefficient (ℓ : π.Space →L[ℂ] ℂ) (x : (X).Space) :
    Continuous (R.harishChandraZeroGroupCoefficient π ℓ x) := ℓ.continuous.comp
  (π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))

section Haar
variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

theorem rightCoefficientModel (h₀ : R.zeroGroup = ⊤) (ℓ : π.Space →L[ℂ] ℂ) :
    R.harishChandraPair.RightCoefficientModel (X).compactAction (X).lieAction
      (R.harishChandraZeroGroupCoefficient π ℓ) where
  measurable x := (R.continuous_harishChandraCoefficient π ℓ x).measurable
  translate k := by
    refine ⟨⟨k, R.maximalCompact_le_zeroGroup k.property⟩, fun x g => ?_⟩
    change ℓ (π.action (g : G) (π.action (k : G) (ι₀ x))) = ℓ (π.action ((g : G) * (k : G)) (ι₀ x))
    rw [map_mul]; rfl
  derivative := by
    rintro _ ⟨Y,rfl⟩
    let a : ℝ → R.zeroGroup := fun t => ⟨R.exp (t • Y), by rw [h₀]; trivial⟩
    have ha : Continuous a := (R.continuous_exp.comp
      (continuous_id.smul continuous_const)).subtype_mk _
    refine ⟨a, ha.measurable, Subtype.ext (by simp [a]), fun x g t => ?_⟩
    change HasDerivAt (fun s : ℝ => ℓ (π.action ((g : G) * R.exp (s • Y)) (ι₀ x)))
      (ℓ (π.action ((g : G) * R.exp (t • Y)) (ι₀ ((X).lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x)))) t
    simp only [map_mul, mul_apply_eq_comp]
    exact hasDerivAt_matrixCoeff_exp (isHarishChandraModuleOf_harishChandra R π.toFrechet)
      (ℓ.comp (π.action (g : G))) Y x t

variable (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- When the zero group is full, tempered bifinite coefficients suffice for
infinitesimal unitarity of an irreducible admissible Hilbert representation. -/
theorem isUnitarizable_of_temperedBifinite (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hirr : (X).IsIrreducible)
    (htemp : HasTemperedBifiniteCoefficients R π μ) :
    R.harishChandraPair.IsUnitarizable (X).compactAction (X).lieAction := by
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  let : MeasurableMul₂ R.zeroGroup := ⟨continuous_mul.measurable⟩
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let ν : Measure R.maximalCompact := Measure.haarMeasure ⊤
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts R.maximalCompact))⟩
  let : ν.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace ν
  let : Nontrivial (X).Space := hirr.1
  obtain ⟨v,hv⟩ := exists_ne (0 : (X).Space)
  obtain ⟨ℓ,hℓ,hbi⟩ := exists_bifinite_functional R π ν (ι₀ v)
    (fun h => hv (Subtype.ext h)) v.property.1
  let T := R.harishChandraZeroGroupCoefficient π ℓ
  have hm (x : (X).Space) (p : ℝ) (hp : 2 < p) : MemLp (T x) (.ofReal p) μ :=
    htemp (ι₀ x) x.property.1 ℓ (hbi _ x.property.1) p hp
  have hpos (p : ℝ) (hp : 2 < p) : 0 < lpNorm (T v) (.ofReal p) μ := by
    refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm ?_)
    intro h
    have he := (lpNorm_eq_zero (hm v p hp) (by positivity)).mp h
    have he' := Measure.eq_of_ae_eq he (R.continuous_harishChandraCoefficient π ℓ v) continuous_const
    have H := congrFun he' 1
    change ℓ (π.action (1 : G) (ι₀ v)) = 0 at H
    rw [map_one, one_apply_eq_self] at H
    exact hℓ H
  have hπ : IsTopologicallyIrreducibleLC π.action :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule (π := π.toFrechet) hadm
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)).mpr hirr
  exact (R.rightCoefficientModel π h₀ ℓ).isUnitarizable v hv hm hpos
    (exists_lpNorm_le π R ℓ μ ν h₀ hadm hπ hm)

end Haar

end Langlands.RealReductive.RealReductiveGroup
