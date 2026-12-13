import Langlands.Representation.RealReductive.Bridge.ClozelMatrixTestStatement
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Extension of smooth test functions to the matrix entries -/

namespace Langlands.RealReductive.Bridge

open Langlands.LinearLieGroup Langlands.Shimura.ClozelRealPlace
open scoped Manifold ContDiff _root_.Topology

set_option autoImplicit false

universe v
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1500000 in
theorem clozelMatrixTest : ClozelMatrixTestStatement.{v} := by
  intro n G _ _ _ R f hf hc hfg a
  refine ⟨⟨hc.mul_left (f := fun _ => a), ?_⟩, ?_⟩
  case refine_2 =>
    let S := Submodule.span ℂ (Set.range fun p : R.maximalCompact × R.maximalCompact =>
      fun g : G => f ((p.1 : G) * g * (p.2 : G)))
    have : FiniteDimensional ℂ S := (Submodule.fg_iff_finiteDimensional S).mp hfg
    apply Submodule.finiteDimensional_of_le (S₂ := S)
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact S.smul_mem a (Submodule.subset_span (Set.mem_range_self p))
  let := moduleNormedRing (MatrixAlgebra n)
  let := moduleNormedAlgebra (MatrixAlgebra n)
  have := moduleNormedRing_completeSpace (MatrixAlgebra n)
  let := R.rangeChartedSpace
  let := R.expChartedSpace
  have := R.lieGroup ∞
  let E := Fin n → Fin n → ℂ
  let u (g : G) : E := fun i j => (R.toUnits g : MatrixAlgebra n) () i j
  let b : E →ₗ[ℝ] MatrixAlgebra n :=
    { toFun := fun y _ => Matrix.of y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hu : Continuous u := by
    let l : MatrixAlgebra n →ₗ[ℝ] E :=
      { toFun := fun x i j => x () i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact l.toContinuousLinearMap.continuous.comp
      (Units.continuous_val.comp R.isEmbedding.continuous)
  let t (y : E) := {z : ℂ | ∀ g, u g = y → f g = z}
  have ht (y : E) : Convex ℝ (t y) := by
    intro x hx z hz c d _ _ h g hg
    rw [← hx g hg, ← hz g hg, ← add_smul, h, one_smul]
  have hloc (y : E) : ∃ U ∈ 𝓝 y, ∃ F : E → ℂ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F U ∧
      ∀ z ∈ U, F z ∈ t z := by
    by_cases hy : y ∈ u '' tsupport f
    · obtain ⟨g₀, _, rfl⟩ := hy
      let q (z : E) := (R.toUnits (g₀⁻¹) : MatrixAlgebra n) * b z
      have hq : ContDiff ℝ ∞ q := contDiff_const.mul b.toContinuousLinearMap.contDiff
      have hqg (g : G) : q (u g) = (R.toUnits (g₀⁻¹ * g) : MatrixAlgebra n) := by
        rw [map_mul]; rfl
      let L := R.isExpLieAlgebra
      let Ω := q ⁻¹' L.nhdOne
      let ψ (z : E) : R.lieAlgebra :=
        subspaceProj R.lieAlgebra.toSubmodule ((expPartialHomeomorph (MatrixAlgebra n)).symm (q z))
      have hψ : ContDiffOn ℝ ∞ ψ Ω :=
        (subspaceProj R.lieAlgebra.toSubmodule).contDiff.comp_contDiffOn
          ((contDiffOn_expPartialHomeomorph_symm (MatrixAlgebra n)).comp hq.contDiffOn
            (fun _ hz => L.nhdOne_subset_target hz))
      have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp :=
        ((R.contMDiff_rangeEquiv_and_symm ∞).2.comp L.contMDiff_expG)
      have hm : ContDiff ℝ ∞ (fun X : R.lieAlgebra => f (g₀ * R.exp X)) :=
        (hf.comp (contMDiff_const.mul he)).contDiff
      refine ⟨Ω, (L.isOpen_nhdOne.preimage hq.continuous).mem_nhds ?_,
        fun z => f (g₀ * R.exp (ψ z)), (hm.comp_contDiffOn hψ).contMDiffOn, ?_⟩
      · change q (u g₀) ∈ L.nhdOne
        rw [hqg, inv_mul_cancel, map_one, Units.val_one]
        exact L.one_mem_nhdOne
      · rintro _ hz g rfl
        have hs : g ∈ (R.expChart g₀).source := by
          refine ⟨Set.mem_univ _, ?_⟩
          change ((R.toUnits g₀)⁻¹ * R.toUnits g : (MatrixAlgebra n)ˣ).val ∈ L.nhdOne
          rw [← map_inv, ← map_mul, ← hqg]
          exact hz
        have hchart : R.expChart g₀ g = ψ (u g) := by
          unfold ψ
          rw [hqg, map_mul, map_inv]
          rfl
        have h := (R.expChart g₀).left_inv hs
        rw [hchart, R.expChart_symm_apply] at h
        exact congrArg f h.symm
    · refine ⟨(u '' tsupport f)ᶜ, (hc.image hu).isClosed.isOpen_compl.mem_nhds hy,
        fun _ => 0, contMDiffOn_const, ?_⟩
      rintro _ hz g rfl
      exact image_eq_zero_of_notMem_tsupport (fun hg => hz ⟨g, hg, rfl⟩)
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) ht hloc
  exact ⟨fun y => a * F y, contDiff_const.mul F.contMDiff.contDiff,
    fun g => congrArg (a * ·) (hF (u g) g rfl)⟩

end Langlands.RealReductive.Bridge
