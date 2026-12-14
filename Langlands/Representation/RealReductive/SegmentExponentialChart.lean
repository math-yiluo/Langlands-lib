import Langlands.Analysis.SegmentLogarithm
import Langlands.Representation.RealReductive.CartanDescentCompact
import Langlands.Representation.RealReductive.ExponentialHaarPullbackStatement
import Langlands.Representation.RealReductive.ProductExpChart

/-! # The segment logarithm in a full linear real reductive group -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis Filter Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The part of the Lie algebra selected by the segment logarithm branch. -/
def segmentSource : Set R.lieAlgebra := {X | (X : A) ∈ segmentExpDomain A}

@[simp] theorem zero_mem_segmentSource : (0 : R.lieAlgebra) ∈ R.segmentSource :=
  zero_mem_segmentExpDomain

theorem isOpen_segmentSource : IsOpen R.segmentSource :=
  isOpen_segmentExpDomain.preimage (continuous_subtype_val (p := fun a => a ∈ R.lieAlgebra))

/-- A total extension of the inverse coordinates. Its values are used on
the exponential image of `segmentSource`. -/
def segmentCoordinates (g : R.zeroGroup) : R.lieAlgebra :=
  R.lieAlgebra.toSubmodule.subtype.leftInverse (segmentLog (R.descentVal g))

variable (h₀ : R.zeroGroup = ⊤)

theorem descentVal_fullExp (X : R.lieAlgebra) :
    R.descentVal (R.fullExp h₀ X) = NormedSpace.exp (X : A) := R.coe_toUnits_exp X

theorem segmentCoordinates_fullExp {X : R.lieAlgebra} (hX : X ∈ R.segmentSource) :
    R.segmentCoordinates (R.fullExp h₀ X) = X := by
  unfold segmentCoordinates
  rw [R.descentVal_fullExp, segmentLog_exp (show (X : A) ∈ segmentExpDomain A from hX)]
  exact LinearMap.leftInverse_apply_of_inj R.lieAlgebra.toSubmodule.ker_subtype X

theorem fullExp_image_segmentSource : R.fullExp h₀ '' R.segmentSource =
    (R.descentVal ⁻¹' segmentLogDomain A) ∩
    ((segmentLog ∘ R.descentVal) ⁻¹' (R.lieAlgebra : Set A)) := by
  ext g
  constructor
  · rintro ⟨X,hX,rfl⟩
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply, R.descentVal_fullExp]
    change (X : A) ∈ segmentExpDomain A at hX
    rw [segmentLog_exp hX]
    exact ⟨exp_mem_segmentLogDomain hX,X.property⟩
  · rintro ⟨hx,hL⟩
    change R.descentVal g ∈ segmentLogDomain A at hx
    let X : R.lieAlgebra := ⟨segmentLog (R.descentVal g),hL⟩
    refine ⟨X,⟨R.descentVal g,hx,rfl⟩,?_⟩
    apply R.isClosedEmbedding_zeroGroupToUnits.injective
    apply Units.ext
    change R.descentVal (R.fullExp h₀ X) = R.descentVal g
    rw [R.descentVal_fullExp]
    exact exp_segmentLog hx

theorem continuousOn_segmentCoordinates :
    ContinuousOn R.segmentCoordinates (R.fullExp h₀ '' R.segmentSource) := by
  rw [R.fullExp_image_segmentSource]
  exact R.lieAlgebra.toSubmodule.subtype.leftInverse.continuous_of_finiteDimensional.comp_continuousOn
    (contDiffOn_segmentLog.continuousOn.comp R.continuous_descentVal.continuousOn
      (fun _ hx => hx.1))

theorem isClosed_inter_fullExp_image_segmentSource {K : Set R.zeroGroup} (hK : IsClosed K)
    (hsub : K ⊆ R.descentVal ⁻¹' segmentLogDomain A) :
    IsClosed (K ∩ (R.fullExp h₀ '' R.segmentSource)) := by
  rw [R.fullExp_image_segmentSource, ← inter_assoc, inter_eq_self_of_subset_left hsub]
  exact (contDiffOn_segmentLog.continuousOn.comp R.continuous_descentVal.continuousOn
    (show MapsTo R.descentVal K (segmentLogDomain A) from hsub)).preimage_isClosed_of_isClosed
      hK R.lieAlgebra.toSubmodule.closed_of_finiteDimensional

theorem segmentSource_haar (h : ExponentialHaarPullbackStatement R) :
    IsOpen (R.fullExp h₀ '' R.segmentSource) ∧
    ∀ [MeasurableSpace R.lieAlgebra] [BorelSpace R.lieAlgebra]
      (μ : Measure R.zeroGroup) [μ.IsHaarMeasure],
      ∃ (σ : Measure R.lieAlgebra) (_ : σ.IsAddHaarMeasure) (j : R.lieAlgebra → ℝ),
        ContDiffOn ℝ ∞ j R.segmentSource ∧ j 0 = 1 ∧
        ∀ f : R.zeroGroup → ℂ, Continuous f → HasCompactSupport f →
          tsupport f ⊆ R.fullExp h₀ '' R.segmentSource →
          (∫ g, f g ∂μ) = ∫ X in R.segmentSource, (j X : ℂ) * f (R.fullExp h₀ X) ∂σ := by
  refine h h₀ _ R.isOpen_segmentSource R.zero_mem_segmentSource segmentLog ?_
  intro X hX
  rw [R.coe_toUnits_exp]
  change (X : A) ∈ segmentExpDomain A at hX
  exact ⟨contDiffOn_segmentLog.contDiffAt (isOpen_segmentLogDomain.mem_nhds
    (exp_mem_segmentLogDomain hX)), segmentLog_exp hX⟩

theorem adjoint_mem_segmentSource (x : R.zeroGroup) {X : R.lieAlgebra}
    (hX : X ∈ R.segmentSource) : R.adjoint (x : G)⁻¹ X ∈ R.segmentSource := by
  have he : (R.adjoint (x : G)⁻¹ X : A) = R.descentConj x X := by
    rw [R.coe_adjoint_apply, map_inv]
    rfl
  let e := (R.descentConj x).toAlgHom
  change (R.adjoint (x : G)⁻¹ X : A) ∈ segmentExpDomain A
  rw [he]
  obtain ⟨a,ha,haX⟩ := hX
  exact ⟨e a, map_mem_segmentLogDomain e ha,
    (map_segmentLog e e.toLinearMap.continuous_of_finiteDimensional ha).symm.trans
      (congrArg e haX)⟩

theorem fullExp_adjoint (x : R.zeroGroup) (X : R.lieAlgebra) :
    R.fullExp h₀ (R.adjoint (x : G)⁻¹ X) = x⁻¹ * R.fullExp h₀ X * x := by
  apply Subtype.ext
  change R.exp (R.adjoint (x : G)⁻¹ X) = (x : G)⁻¹ * R.exp X * (x : G)
  rw [R.exp_adjoint_eq, inv_inv]

/-- Localize a function of the logarithm with an ambient cutoff, extending
by zero away from the exponential chart. -/
def segmentMultiplier (χ : A → ℝ) (F : R.lieAlgebra → ℂ) : R.zeroGroup → ℂ :=
  (R.fullExp h₀ '' R.segmentSource).indicator fun g =>
    (χ (R.descentVal g) : ℂ) * F (R.segmentCoordinates g)

variable {χ : A → ℝ} {F : R.lieAlgebra → ℂ}

theorem segmentMultiplier_fullExp (χ : A → ℝ) (F : R.lieAlgebra → ℂ)
    {X : R.lieAlgebra} (hX : X ∈ R.segmentSource) :
    R.segmentMultiplier h₀ χ F (R.fullExp h₀ X) =
      (χ (NormedSpace.exp (X : A)) : ℂ) * F X := by
  rw [segmentMultiplier, indicator_of_mem (mem_image_of_mem _ hX),
    R.segmentCoordinates_fullExp h₀ hX, R.descentVal_fullExp]

theorem segmentMultiplier_conj (hχ : ∀ (e : A ≃ₐ[ℝ] A) a, χ (e a) = χ a)
    (hF : ∀ (g : G) X, F (R.adjoint g X) = F X) (x g : R.zeroGroup) :
    R.segmentMultiplier h₀ χ F (x⁻¹ * g * x) = R.segmentMultiplier h₀ χ F g := by
  by_cases hg : g ∈ R.fullExp h₀ '' R.segmentSource
  · obtain ⟨X,hX,rfl⟩ := hg
    rw [← R.fullExp_adjoint, R.segmentMultiplier_fullExp h₀ χ F (R.adjoint_mem_segmentSource x hX),
      R.segmentMultiplier_fullExp h₀ χ F hX, hF, ← R.descentVal_fullExp h₀,
      ← R.descentVal_fullExp h₀, R.fullExp_adjoint, ← R.descentConj_val, hχ]
  · have hg' : x⁻¹ * g * x ∉ R.fullExp h₀ '' R.segmentSource := by
      rintro ⟨X,hX,he⟩
      apply hg
      refine ⟨_,R.adjoint_mem_segmentSource x⁻¹ hX,?_⟩
      rw [R.fullExp_adjoint, he]
      group
    rw [segmentMultiplier, indicator_of_notMem hg', indicator_of_notMem hg]

theorem tsupport_segmentMultiplier (hχ : tsupport χ ⊆ segmentLogDomain A)
    (F : R.lieAlgebra → ℂ) : tsupport (R.segmentMultiplier h₀ χ F) ⊆
      (R.descentVal ⁻¹' tsupport χ) ∩ (R.fullExp h₀ '' R.segmentSource) := by
  refine closure_minimal ?_ (R.isClosed_inter_fullExp_image_segmentSource h₀
    ((isClosed_tsupport χ).preimage R.continuous_descentVal) (preimage_mono hχ))
  intro x hx
  change R.segmentMultiplier h₀ χ F x ≠ 0 at hx
  have hx' : x ∈ R.fullExp h₀ '' R.segmentSource := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  rw [segmentMultiplier, indicator_of_mem hx'] at hx
  exact ⟨subset_tsupport χ (show χ (R.descentVal x) ≠ 0 by
    intro h; simp [h] at hx),hx'⟩

theorem continuous_segmentMultiplier (ho : IsOpen (R.fullExp h₀ '' R.segmentSource))
    (hχ : tsupport χ ⊆ segmentLogDomain A) (hc : Continuous χ) (hF : Continuous F) :
    Continuous (R.segmentMultiplier h₀ χ F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport (R.segmentMultiplier h₀ χ F)
  · have hn := ho.mem_nhds (R.tsupport_segmentMultiplier h₀ hχ F hx).2
    apply ContinuousAt.congr (((hc.comp R.continuous_descentVal).continuousAt.ofReal).mul
      (hF.continuousAt.comp (R.continuousOn_segmentCoordinates h₀ |>.continuousAt hn)))
    filter_upwards [hn] with y hy
    exact (indicator_of_mem hy (fun g => (χ (R.descentVal g) : ℂ) * F (R.segmentCoordinates g))).symm
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

end Langlands.RealReductive.RealReductiveGroup
