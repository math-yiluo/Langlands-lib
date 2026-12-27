import Langlands.Endoscopy.Weighted.DensityChart
import Langlands.Endoscopy.Weighted.DensityCouplingProof
import Langlands.Group.GL.LocalFieldTopology

/-! # An orbit chart from a unipotent density -/

open Filter Topology MeasureTheory
open Langlands.GroupScheme
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m

attribute [local instance] radicalTop radicalMeasurable

namespace DensityData

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)} {R : RadicalOrbit F S}

private local instance : MeasurableSpace F := borel F

/-- The measurable equivalence with a finite power of the local field gives a
measurable diagonal on the unipotent variable. -/
theorem measurableEq (A : DensityData.{t,m} R) : MeasurableEq A.X := by
  have : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have : T2Space F := LocalFieldTopology.t2Space F
  have : BorelSpace F := ⟨rfl⟩
  let w := A.e.symm 0
  let f : A.X → (A.idx → F) := fun x => A.e ((x, w.1.2), w.2)
  have hf : Measurable f :=
    A.e.measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hinj : Function.Injective f := fun x y hxy => by
    have h := A.e.injective hxy
    simp only [Prod.mk.injEq, and_true] at h
    exact h
  refine ⟨?_⟩
  have hdiag : Set.diagonal A.X = Prod.map f f ⁻¹' Set.diagonal (A.idx → F) := by
    ext p
    simp only [Set.mem_diagonal_iff, Set.mem_preimage, Prod.map_fst, Prod.map_snd, hinj.eq_iff]
  rw [hdiag]
  exact measurableSet_diagonal.preimage (hf.prodMap hf)

/-- The section set of `MeasurableDiagonal.DensitySectionStatement` and its joint measure give
coordinates. -/
theorem nonempty_coordinates_of_section (h : MeasurableDiagonal.DensitySectionStatement.{t,t})
    (A : DensityData.{t,m} R) : Nonempty A.Coordinates := by
  have := A.measurableEq
  obtain ⟨B, π, hB, hBT, -, -, hjoint, hagree⟩ :=
    h A.ν A.dx A.τ A.mass A.T A.K A.mT A.mK A.fT A.fK A.d A.md A.values A.bound A.sections
      A.density
  have : SigmaFinite π := by
    have : SigmaFinite (π.map Prod.fst) := by rw [hjoint.1.map_eq]; infer_instance
    exact SigmaFinite.of_map π measurable_fst.aemeasurable this
  obtain ⟨L, hL⟩ := A.bκ
  refine ⟨{
    B := B
    π := π
    joint := hjoint
    agree := hagree
    measurable := ?_
    bounded := ⟨max L 0, fun a _ => ?_⟩
    compatible := ?_
    volume := ?_
    support := ?_ }⟩
  · exact ((A.mκ.comp measurable_fst).indicator hB).comp A.e.symm.measurable.fst
  · change ‖B.indicator (fun p => A.κ p.1) (A.e.symm a).1‖ ≤ max L 0
    by_cases ha : (A.e.symm a).1 ∈ B
    · rw [Set.indicator_of_mem ha]
      exact (hL _ (hBT ha).1).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem ha, norm_zero]
      exact le_max_right _ _
  · exact hjoint.1.quasiMeasurePreserving.ae A.compatible
  · exact A.volume.comp (hjoint.2.prod (MeasurePreserving.id A.du))
  · filter_upwards [A.support] with b hb y
    filter_upwards [hjoint.1.quasiMeasurePreserving.ae (hb y), hagree] with p hp hpa
    filter_upwards [hp] with n hn
    obtain ⟨hout, hin⟩ := hn
    by_cases hT : p.1 ∈ A.T
    · have hpB : p.2 ∈ B := hpa.1.mp hT
      have hpe : p.1 = p.2.1 := hpa.2 hT
      rw [hin hT p.2.2 (hBT hpB).2]
      have hp2 : ((p.1, p.2.2) : A.X × A.Z) = p.2 := by rw [hpe]
      rw [hp2]
      by_cases hw : A.e (p.2, n) ∈ A.W
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        simp only [coefficient, MeasurableEquiv.symm_apply_apply, Set.indicator_of_mem hpB, hpe]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
    · have hpB : p.2 ∉ B := fun hb => hT (hpa.1.mpr hb)
      rw [hout hT]
      by_cases hw : A.e (p.2, n) ∈ A.W
      · rw [Set.indicator_of_mem hw]
        simp only [coefficient, MeasurableEquiv.symm_apply_apply, Set.indicator_of_notMem hpB,
          zero_mul]
      · rw [Set.indicator_of_notMem hw]

end DensityData

/-- The reduction of `DensityChartStatement` to `MeasurableDiagonal.DensitySectionStatement`
for the unipotent variable and the auxiliary variable in the same universe. -/
theorem densityChart_of_section (h : MeasurableDiagonal.DensitySectionStatement.{t,t}) :
    DensityChartStatement.{t,m} :=
  fun A => A.nonempty_coordinates_of_section h

/-- A unipotent density and the support data give joint coordinates for the orbit chart. -/
theorem densityChart : DensityChartStatement.{t,m} :=
  densityChart_of_section MeasurableDiagonal.densityCoupling.{t,t}.2

end Langlands.Endoscopy.Weighted.Unramified
