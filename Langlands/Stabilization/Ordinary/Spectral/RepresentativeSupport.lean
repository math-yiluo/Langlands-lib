import Langlands.Stabilization.Ordinary.Spectral.OrbitalTransfer
import Langlands.Stabilization.Ordinary.Spectral.UnitaryInduction

/-! Component support of the adelic and level representatives of transfer. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open scoped Classical
open Langlands.Global Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Ordinary.Spectral

universe w u v z

variable {F : Type} [Field F] [NumberField F]

section Adelic

open AdelicDiscrete
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace DiscreteInduction.Link

variable {X Y : Site.{w} F} {c : ProperClass X.S} (E : Link X c Y)

/-- The smallest subspace containing the adelic images of all the target
tensors at the levels of a link. -/
def targetSpan : Submodule ℂ Y.Test :=
  ⨆ j, LinearMap.range (E.levels.target j).adelic

theorem mem_targetSpan (j : E.levels.I) (g : E.setup.target.At (E.levels.places j)) :
    (E.levels.target j).adelic g ∈ E.targetSpan :=
  (le_iSup (fun j => LinearMap.range (E.levels.target j).adelic) j :
    LinearMap.range (E.levels.target j).adelic ≤ E.targetSpan) ⟨g, rfl⟩

theorem mem_targetSpan_of_project {x : X.Test} {y : Y.Test}
    (hy : E.levels.kernel.mkQ y = E.valid.transferMap x) : y ∈ E.targetSpan := by
  have hk : E.levels.kernel ≤ E.targetSpan := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, g, rfl, _⟩
    exact E.mem_targetSpan j g
  obtain ⟨m⟩ := E.nonempty_matching x
  have hq : E.levels.kernel.mkQ
      (y - (E.levels.target m.level).adelic m.g) = 0 := by
    rw [map_sub, hy, sub_eq_zero]
    exact (congrArg E.valid.transferMap m.source.symm).trans
      (E.valid.transferMap_match (i := m.level) m.transfer)
  have hsub := hk (Submodule.Quotient.mk_eq_zero _ |>.mp hq)
  exact (E.targetSpan.sub_mem_iff_left (E.mem_targetSpan m.level m.g)).mp hsub

theorem representative_mem_targetSpan (x : X.Test) :
    E.valid.representative x ∈ E.targetSpan :=
  E.mem_targetSpan_of_project (E.valid.project_representative x)

theorem representative_mem (W : Submodule ℂ Y.Test)
    (hw : ∀ j g, (E.levels.target j).adelic g ∈ W) (x : X.Test) :
    E.valid.representative x ∈ W := by
  have h : E.targetSpan ≤ W := by
    refine iSup_le fun j => ?_
    rintro _ ⟨g, rfl⟩
    exact hw j g
  exact h (E.representative_mem_targetSpan x)

/-- A component missing from all level images also vanishes in the
adelic representative, irrespective of the choice of section. -/
theorem representative_zero_at (i : Y.S.G.Index)
    (h : ∀ j g, (E.levels.target j).atLevel g i = 0) (x : X.Test) :
    E.valid.representative x i = 0 := by
  let W : Submodule ℂ Y.Test := LinearMap.ker (LinearMap.proj i)
  refine E.representative_mem W (fun j g => ?_) x
  change ((E.levels.targetLevel j).test i).adelic ((E.levels.target j).atLevel g i) = 0
  rw [h, map_zero]

theorem character_zero_at (π : DiscreteClass Y.S.G)
    (h : ∀ j g, (E.levels.target j).atLevel g π.1 = 0) (x : X.Test) :
    character Y.data π (E.valid.representative x) = 0 := by
  unfold character UnitaryClass.character
  rw [E.representative_zero_at _ h x, map_zero]
  have hz : π.2.model.integrated (Y.data.component π.1).dg 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp [UnitaryModel.integrated_apply]
  exact (congrArg operatorTrace hz).trans operatorTrace_zero

end DiscreteInduction.Link
end Adelic

section Level

open InvariantRadius
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  RationalTest.component_affine RationalTest.component_finiteType
  Langlands.TraceFormula.Ordinary.componentAffineHom Langlands.TraceFormula.Ordinary.componentFintype
  Presentation.affine

namespace InvariantTuple

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L : D.Level}
    (I : InvariantTuple.{w,u,v} L) (i : G.Index) (y : L.Tests)
    (hy : ∀ j, j ≠ i → y j = 0)

include hy

theorem test_off (j : G.Index) (hj : j ≠ i) : I.test j y = 0 := by
  change Presentation.identify (I.sameLevel j) (y j) = 0
  rw [hy _ hj]
  exact (Presentation.identify (I.sameLevel j)).map_zero

theorem atRadius_supported (t : ℝ) :
    I.atRadius t y = invariantAt (I.transforms i) (I.spectra i) t (I.test i y) := by
  rw [InvariantTuple.atRadius, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    rw [LinearMap.comp_apply, I.test_off i y hy j hj, map_zero]
  · simp

theorem full_supported : I.full y = invariant (I.transforms i) (I.test i y) := by
  rw [InvariantTuple.full, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    rw [LinearMap.comp_apply, I.test_off i y hy j hj, map_zero]
  · simp

theorem unitary_supported {t : ℝ} (U : UnitaryTuple.{w,u,v,z} I t) :
    U.unitary y = (letI := U.measurable
                  (U.series i).unitary (I.test i y)) := by
  let := U.measurable
  rw [U.unitary_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rw [I.test_off i y hy j hj, map_zero]
  · simp

end InvariantTuple

namespace InvariantInduction.Link

variable {X Y : Site.{w,u,v} F} {c : X.Proper} (E : Link X c Y) (i : Y.S.G.Index)
    (h : ∀ g j, j ≠ i → E.target.atLevel g j = 0)

include h

theorem atRadius_single (t : ℝ) (x : X.Test) :
    Y.formulas.atRadius t (E.representative x) =
      invariantAt (Y.formulas.transforms i) (Y.formulas.spectra i) t
        (Y.formulas.test i (E.representative x)) :=
  Y.formulas.atRadius_supported i _ (h (E.tensor x)) t

theorem full_single (x : X.Test) :
    Y.formulas.full (E.representative x) =
      invariant (Y.formulas.transforms i) (Y.formulas.test i (E.representative x)) :=
  Y.formulas.full_supported i _ (h (E.tensor x))

theorem unitary_single {t : ℝ} (U : UnitaryTuple.{w,u,v,z} Y.formulas t) (x : X.Test) :
    U.unitary (E.representative x) =
      (letI := U.measurable
       (U.series i).unitary (Y.formulas.test i (E.representative x))) :=
  Y.formulas.unitary_supported i _ (h (E.tensor x)) U

end InvariantInduction.Link
end Level
end Langlands.Stabilization.Ordinary.Spectral
