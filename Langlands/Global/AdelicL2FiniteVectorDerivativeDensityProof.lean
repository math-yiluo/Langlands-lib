import Langlands.Global.AdelicL2FiniteVectorDerivativeDensityStatement
import Langlands.Global.AdelicArchimedeanFiniteWeights
import Mathlib.Analysis.Convex.Integral

/-! # Fixed-level approximation by compact-finite smooth vectors -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.FiniteVectors Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre
open CompactSmoothFiniteDensity

/-- Compact archimedean averaging respects the fixed level and the invariant
subspace throughout the derivative-topology approximation. -/
theorem adelicL2FiniteVectorDerivativeDensity :
    AdelicL2FiniteVectorDerivativeDensityStatement := by
  classical
  intro F _ _ G _ _ hG K hK d hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let I := 𝓘(ℝ, smoothModel F d)
  let D := DerivativeSmoothVectors I π
  let value (w : D) : E := DerivativeSmoothVectors.toSmooth I π w
  dsimp only
  intro V hV hInvariant L hL w hw hwL
  change ∀ l ∈ L, R (ofFinite F G l) (value w) = value w at hwL
  change w ∈ closure {u : D | value u ∈ V ∧ IsCanonicalL2FiniteVector hG K (value u) ∧
    ∀ l ∈ L, R (ofFinite F G l) (value u) = value u}
  let C : Subgroup (AdelicGroupPoints F G) := K ⊓ (finite F G).toMonoidHom.ker
  have hC : ∀ c ∈ C, finite F G c = 1 := fun _ hc => hc.2
  have hCc : IsCompact (C : Set (AdelicGroupPoints F G)) :=
    hK.inter_right (isClosed_singleton.preimage (finite F G).continuous)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hCc
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let ν := Langlands.Analysis.compactProbabilityHaar C
  let r : C →ₜ* InfiniteAdelicGroupPoints F G :=
    (infinite F G).comp ⟨C.subtype, continuous_subtype_val⟩
  have hArch (c : C) : ofInfinite F G (r c) = (c : AdelicGroupPoints F G) := by
    change ofInfinite F G (infinite F G (c : AdelicGroupPoints F G)) = c
    rw [ofInfinite_eq_pair, ← hC c c.property, pair_projections]
  have hπ (c : C) : π (r c) = R (c : AdelicGroupPoints F G) :=
    congrArg R (hArch c)
  let S : Set C(C, ℂ) := Langlands.CompactRepresentativeWeights.finiteWeights (K := C)
  have hS : Dense S := dense_archimedean_finiteWeights F G C hC
  let A := orbitWeightAverage π r ν w
  have hr : r.toContinuousMap (1 : C) = 1 := r.map_one
  have hClose : w ∈ closure (A '' S) :=
    CompactSmoothAverage.smoothVector_mem_closure_dense_orbitAverage π ν
      r.toContinuousMap 1 hr w hS
  have hAverage (a : C(C, ℂ)) :
      value (A a) = ∫ c, a c • R (c : AdelicGroupPoints F G) (value w) ∂ν := by
    change (DerivativeSmoothVectors.toSmooth I π (orbitWeightAverage π r ν w a) : E) = _
    rw [toSmooth_orbitWeightAverage]
    change (∫ c : C, a c • π (r c) (value w) ∂ν) = _
    simp only [hπ]
  refine closure_mono ?_ hClose
  rintro _ ⟨a, ha, rfl⟩
  have hContinuous : Continuous fun c : C => R (c : AdelicGroupPoints F G) (value w) :=
    (continuous_canonicalL2RightAction_orbit hG (value w)).comp continuous_subtype_val
  have hIntegrable : Integrable (fun c : C => a c • R (c : AdelicGroupPoints F G) (value w)) ν :=
    (a.continuous.smul hContinuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMem : value (A a) ∈ V := by
    rw [hAverage]
    exact (V.restrictScalars ℝ).convex.integral_mem hV
      (Eventually.of_forall fun c => V.smul_mem _ (hInvariant _ _ hw)) hIntegrable
  have hFixed (l : FiniteAdelicGroupPoints F G) (hl : l ∈ L) :
      R (ofFinite F G l) (value (A a)) = value (A a) := by
    rw [hAverage, ← (R (ofFinite F G l)).integral_comp_comm hIntegrable]
    apply integral_congr_ae
    filter_upwards [] with c
    have hComm : (c : AdelicGroupPoints F G) * ofFinite F G l =
        ofFinite F G l * (c : AdelicGroupPoints F G) := by
      rw [← hArch c]
      exact (factors_commute F G (r c) l).eq
    rw [map_smul, ← mul_apply_eq_comp, ← map_mul, ← hComm, map_mul,
      mul_apply_eq_comp, hwL l hl]
  refine ⟨hMem, ⟨?_, L, hL, hFixed⟩, hFixed⟩
  let ρ := restrictedRepresentation π r
  have hFin : IsFiniteVector ρ (value (A a)) := isFiniteVector_orbitWeightAverage π r ν w ha
  let : Module.Finite ℂ (orbitSpan ρ (value (A a))) := hFin
  apply Submodule.finiteDimensional_of_le (S₂ := orbitSpan ρ (value (A a)))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  have hk : ofInfinite F G (k : InfiniteAdelicGroupPoints F G) ∈ C :=
    ⟨k.property, finite_ofInfinite F G _⟩
  let c : C := ⟨_, hk⟩
  have h := action_mem_orbitSpan ρ c (value (A a))
  change π (r c) (value (A a)) ∈ _ at h
  rw [hπ] at h
  exact h

end Langlands.Global
