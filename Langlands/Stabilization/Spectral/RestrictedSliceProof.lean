import Langlands.Stabilization.Spectral.RestrictedSlice
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift

/-! # Restricted tests in the height decomposition -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

private theorem compactOutside {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (hL : IsRestrictedLevel (G := G) L) (V : Finset (Langlands.Global.FinitePlace F)) :
    IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)) := by
  classical
  let C : ∀ i, Set (PlaceGroupPoints F G i)
    | .inl _ => {1}
    | .inr v => if v ∈ V then {1} else (L v : Set _)
  have he : (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)) =
      {g | ∀ i, atPlace F G i g ∈ C i} := by
    ext g
    constructor
    · rintro ⟨h, hi, ho⟩ (w | v)
      · change atInfinitePlace F G w g = 1
        rw [atInfinitePlace_eq_atPlace_infinite, h, map_one]
      · by_cases hv : v ∈ V
        · simpa only [C, ite_eq_left hv, Set.mem_singleton_iff] using hi v hv
        · simp only [C, ite_eq_right hv]
          exact ho v hv
    · intro h
      refine ⟨?_, fun v hv => ?_, fun v hv => ?_⟩
      · apply (InfiniteAdelicGroupPoints.completions F G).injective
        rw [map_one]
        funext w
        change InfiniteAdelicGroupPoints.atPlace F G w (infinite F G g) = 1
        rw [← atInfinitePlace_eq_atPlace_infinite]
        exact h (.inl w)
      · simpa only [C, ite_eq_left hv, Set.mem_singleton_iff] using h (.inr v)
      · have hh := h (.inr v)
        simp only [C, ite_eq_right hv] at hh
        exact hh
  rw [he]
  apply isCompact_setOf_forall_atPlace_mem F G C
  · intro a
    filter_upwards [hL.2.1 a] with v hv
    intro k hk
    apply hv k
    by_cases h : v ∈ V
    · have hk1 : k = 1 := by simpa only [C, ite_eq_left h, Set.mem_singleton_iff] using hk
      rw [hk1]
      exact (L v).one_mem
    · simp only [C, ite_eq_right h] at hk
      exact hk
  · rintro (w | v)
    · exact isCompact_singleton
    · dsimp only [C]
      split
      · exact isCompact_singleton
      · exact hL.1 v

set_option maxHeartbeats 700000 in
/-- The regularity and translate estimate for the prescribed restricted tensors. -/
theorem restrictedSlice : RestrictedSliceStatement.{u} := by
  intro hc ht F _ _ G _ _ d hsmooth hG A _ _ _ _ _ B S s L hL V finf fs
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  intro hsm hcs
  have hK := compactOutside L hL V
  have htest : IsAdelicTestFunction F G (restrictedAdelicTest L V finf fs) :=
    isAdelicTestFunction_restrictedProduct F G _ hL.2.1 hL.2.2
      (fun v => (L v).isOpen') hL.1 V finf hsm.continuous hcs
      ((InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff F G hsmooth finf).mpr hsm)
      (fun v => (fs v).val) (fun v _ => (fs v).property)
  have hf : Integrable (restrictedAdelicTest L V finf fs) Measure.haar :=
    htest.1.1.integrable_of_hasCompactSupport htest.2.1
  have hr := S.fourierRegular_of_adelicSmooth hsmooth htest.1 htest.2.1
  exact ⟨hK, htest, hf, hr, integrable_slice S.measure (S.integrable_splitTest hf) hr.1 hr.2,
    hc ht F G hG d hsmooth B.ξ B.continuous_ξ B.normOne s.ν L V s.c hL.1 hK finf fs hsm hcs hf⟩

end Langlands.Stabilization.Spectral
