import Langlands.Representation.RealReductive.Instances.ConnectedRealPoints
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Connected.LocallyConnected

/-! # Connected real points of `GL_n(ℝ)` -/

noncomputable section

open Set Filter Topology

set_option autoImplicit false

namespace Langlands.RealReductive

/-- `GL_n(ℝ)` has connected real points. Its identity component maps to an open
neighborhood of the identity matrix, where analytic uniqueness tests polynomial vanishing. -/
theorem glRealConnectedRealPoints : GLRealConnectedRealPointsStatement := by
  intro n
  let M := Matrix (Fin n) (Fin n) ℝ
  let := moduleNormedRing M
  let := moduleNormedAlgebra M
  let := moduleNormedRing_completeSpace M
  refine ⟨?_, ?_⟩
  · rw [glReal.toUnits_eq, glReal.hull_eq]
    exact (Subgroup.eq_top_iff' _).mpr (fun g => ⟨g, rfl⟩)
  intro p hp hzero u _
  let val : (glReal n).hull → M := fun g => ((g : Mˣ) : M)
  have hopen : IsOpenEmbedding val := by
    have h : IsOpen ((glReal n).hull : Set Mˣ) := by
      rw [glReal.hull_eq, Subgroup.coe_top]
      exact isOpen_univ
    exact Units.isOpenEmbedding_val.comp h.isOpenEmbedding_subtypeVal
  let := hopen.locallyConnectedSpace
  have hnhds : val '' connectedComponent (1 : (glReal n).hull) ∈ 𝓝 (1 : M) :=
    (hopen.isOpenMap _ isOpen_connectedComponent).mem_nhds
      ⟨1, mem_connectedComponent, rfl⟩
  have hp₀ : p =ᶠ[𝓝 (1 : M)] fun _ => 0 := by
    filter_upwards [hnhds] with x hx
    obtain ⟨g, hg, rfl⟩ := hx
    exact hzero g hg
  exact congrFun ((analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id hp)
    |>.eq_of_eventuallyEq analyticOnNhd_const hp₀) (u : M)

end Langlands.RealReductive
