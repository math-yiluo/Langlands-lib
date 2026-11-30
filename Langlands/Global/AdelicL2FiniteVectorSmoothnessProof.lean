import Langlands.Global.AdelicL2FiniteVectorSmoothnessStatement
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Representation.Archimedean.GardingDensity
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # Smoothness from archimedean reproduction on the canonical quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff InnerProductSpace Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre
  Langlands.TraceFormula.IsotypicTrace

/-- Apply smooth compact reproduction in the irreducible subspace, then include the
Gårding vector into the ambient quotient Hilbert space. -/
theorem adelicL2FiniteVectorSmoothness : AdelicL2FiniteVectorSmoothnessStatement := by
  classical
  intro F _ _ G _ _ hG d hsmooth K hK
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  intro V hV w hw hwfin
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let M := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let R := canonicalL2BoundedRightAction hG
  let arch := (ofInfinite F G).toMonoidHom
  change Langlands.Archimedean.IsSmoothVector I (R.comp arch) w
  by_cases hw0 : w = 0
  · subst w
    exact (Langlands.Archimedean.smoothVectors I (R.comp arch)).zero_mem
  let : CompleteSpace V := hV.1.completeSpace_coe
  let π := restrictAction R V hV.2.2.1
  let v : V := ⟨w, hw⟩
  have hv0 : v ≠ 0 := fun e => hw0 (congrArg Subtype.val e)
  have hIrr : IsTopologicallyIrreducible π :=
    ⟨⟨⟨v, 0, hv0⟩⟩, restrictAction_irreducible R V hV.2.2.1 hV.2.2.2⟩
  have hNorm (g : AdelicGroupPoints F G) (x : V) : ‖π g x‖ = ‖x‖ :=
    norm_canonicalL2RightAction hG g x.val
  have hInner (g : AdelicGroupPoints F G) (x y : V) :
      ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    (show V →ₗᵢ[ℂ] V from ⟨(π g).toLinearMap, hNorm g⟩).inner_map_map _ _
  have hOrbit (x : V) : Continuous fun g : AdelicGroupPoints F G => π g x :=
    (continuous_canonicalL2RightAction_orbit hG x.val).subtype_mk _
  let Kinf := K.comap arch
  let W := Submodule.span ℂ (Set.range fun k : Kinf => π (arch k.val) v)
  have hSpan : W.map V.subtype = Submodule.span ℂ
      (Set.range fun k : Kinf => R (arch k.val) w) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let : FiniteDimensional ℂ (W.map V.subtype) := hSpan.symm ▸ hwfin.1
  have hKfin : FiniteDimensional ℂ W :=
    Module.Finite.equiv (Submodule.equivMapOfInjective V.subtype V.subtype_injective W).symm
  obtain ⟨L, hLo, hL⟩ := hwfin.2
  obtain ⟨k, u, hk, hks, _, heq⟩ :=
    exists_archimedean_smooth_convolution_of_adelicFinite hsmooth
      (adelicDifferentialCommutator_of_smooth F G hsmooth)
      π hG hInner hNorm hOrbit hIrr Kinf hK.isMaximalCompact_comap_ofInfinite
      L hLo v hv0 hKfin (fun l hl => Subtype.ext (hL l hl))
  have hContinuous : IsContinuousRepresentation (π.comp arch) :=
    continuous_action_of_isometric_orbits (π.comp arch) (fun a x => hNorm (arch a) x)
      (fun x => (hOrbit x).comp (ofInfinite F G).continuous)
  have hSmooth : Langlands.Archimedean.IsSmoothVector I (π.comp arch) v := by
    rw [heq]
    exact isSmoothVector_gardingIntegral (Measure.haar : Measure M) (π.comp arch)
      hContinuous k hks hk u
  have hIncl : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x : V => x.val) :=
    (V.subtypeL.restrictScalars ℝ).contDiff.contMDiff
  exact hIncl.comp hSmooth

end Langlands.Global
