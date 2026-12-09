import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.Schwartz
import Langlands.Geometry.Manifold.LinearLieGroup.AnalyticHaarNull
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.WeylDiscriminantPolynomial

/-! # The regular set in the zero group -/

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure Set Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private zeroToUnits isClosedEmbedding_zeroToUnits from Langlands.Representation.RealReductive.Schwartz

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The given linear realization restricted to the zero group. -/
def zeroGroupToUnits : R.zeroGroup →* Aˣ :=
  zeroToUnits R

theorem isClosedEmbedding_zeroGroupToUnits : IsClosedEmbedding R.zeroGroupToUnits :=
  isClosedEmbedding_zeroToUnits R

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem adjoint_eq_one_of_mem_splitComponent {s : G} (hs : s ∈ R.splitComponent) :
    R.adjoint s = 1 := by
  obtain ⟨X, hX, rfl⟩ := R.mem_splitComponent.mp hs
  ext Y
  change ((R.adjoint (R.exp X) Y : R.lieAlgebra) : A) = (Y : A)
  have h := (R.commute_of_mem_lieSplitComponent hX Y).exp_left
  rw [← R.coe_toUnits_exp X] at h
  rw [R.coe_adjoint_apply, h.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- The regular set meets each connected component of the zero group. -/
theorem exists_isRegular_mem_zeroGroup_connectedComponent (hR : R.IsConnectedRealPoints)
    (g : R.zeroGroup) : ∃ x ∈ connectedComponent g, R.IsRegular (x : G) := by
  obtain ⟨e, he⟩ := ((splitComponentProduct A G R).2.2
    (connectedRealPointsInnerType A G R hR)).1.2
  obtain ⟨y, hy, hyr⟩ := R.exists_isRegular_mem_connectedComponent hR (g : G)
  let x := (e.symm y).1
  have hg : e (g, 1) = (g : G) := by simp [he]
  have hp : (e.symm (g : G)).1 = g := by rw [← hg, e.symm_apply_apply]
  have hx := (continuous_fst.comp e.symm.continuous).image_connectedComponent_subset (g : G)
    (mem_image_of_mem (Prod.fst ∘ e.symm) hy)
  change x ∈ connectedComponent (e.symm (g : G)).1 at hx
  rw [hp] at hx
  have hay : R.adjoint y = R.adjoint (x : G) := by
    calc
      R.adjoint y = R.adjoint (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = R.adjoint (x : G) := by
        rw [he, map_mul, R.adjoint_eq_one_of_mem_splitComponent (e.symm y).2.property, mul_one]
  refine ⟨x, hx, ?_⟩
  simpa only [IsRegular, weylDiscriminant, weylDiscriminantCoefficients, hay] using hyr

/-- The regular set in the zero group is open. -/
theorem isOpen_regularZeroGroup : IsOpen {γ : R.zeroGroup | R.IsRegular (γ : G)} :=
  R.isOpen_regularSet.preimage continuous_subtype_val

/-- The regular set in the zero group has full Haar measure for connected real points. -/
theorem ae_isRegular_zeroGroup (hR : R.IsConnectedRealPoints) (μ : Measure R.zeroGroup)
    [IsHaarMeasure μ] : ∀ᵐ γ : R.zeroGroup ∂μ, R.IsRegular (γ : G) := by
  let Z := R.zeroGroupToUnits.range
  have hZ : IsClosed (Z : Set Aˣ) := by
    rw [show (Z : Set Aˣ) = Set.range R.zeroGroupToUnits from MonoidHom.coe_range _]
    exact R.isClosedEmbedding_zeroGroupToUnits.isClosed_range
  let e : R.zeroGroup ≃ₜ* Z := rangeHomeomorph R.isClosedEmbedding_zeroGroupToUnits
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have he (z : R.zeroGroup) : ((e z : Z) : Aˣ) = R.toUnits (z : G) := rfl
  have hne (z : Z) : ∃ x ∈ connectedComponent z, p.val (x : Aˣ) ≠ 0 := by
    obtain ⟨x, hx, hr⟩ := R.exists_isRegular_mem_zeroGroup_connectedComponent hR (e.symm z)
    refine ⟨e x, ?_, ?_⟩
    · have h := e.continuous.image_connectedComponent_subset (e.symm z) (mem_image_of_mem e hx)
      change e x ∈ connectedComponent (e (e.symm z)) at h
      rwa [e.apply_symm_apply] at h
    · rw [he]
      exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (x : G)).mp hr
  have hae := (isExpLieAlgebra_of_isClosed Z hZ).ae_ne_zero_of_analytic (μ.map e) hp hne
  have hme : Measurable e := e.continuous.measurable
  filter_upwards [ae_of_ae_map hme.aemeasurable hae] with z hz
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (z : G)).mpr hz

end Langlands.RealReductive.RealReductiveGroup
