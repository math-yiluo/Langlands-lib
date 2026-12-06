import Langlands.Global.GeneralLinearResidualBlockSwapSphericalFactors
import Langlands.Global.RankinSelberg.PartialEulerProductConvergence

/-! # Spherical block-swap kernels for cuspidal presentations -/

noncomputable section

open MeasureTheory NumberField

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairBoundaryNonvanishing (partialEulerFactor)
open CuspidalPairEulerConvergence (norm_spectralPoint two_le_residueCardinality)
open CuspidalPairFunctionalEquation (residueCardinality)
open RankinSelberg (spectralPoint)
open RankinSelbergGlobal (exists_hasSatakeBound_presentation)
open RankinSelbergGlobal.EqualEulerLocal (mem_ofTuple)

universe u uQ

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r t : ℕ} {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{u, uQ} T) (D' : CuspidalSpectralPresentation.{u, uQ} T')

private local instance (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).valuativeRel
private local instance (v : FinitePlace F) : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
  (CompletionPadic.topologicalData v).localField
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

local notation "Rect" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)

/-- Local data for the spherical block-swap kernel from two spectral presentations.
For a pair of inducing factors, use the dual of the second factor as the second input. -/
structure BlockSwapSphericalParameters (v : FinitePlace F)
    (hv : v ∉ D.exceptional) (hv' : v ∉ D'.exceptional) where
  uniformizer : (FiniteCompletion F v)ˣ
  ord_uniformizer : FML.ord (FiniteCompletion F v) (uniformizer : FiniteCompletion F v) = 1
  leftTuple : Fin (r + 1) → ℂˣ
  rightDualTuple : Fin (t + 1) → ℂˣ
  leftSpectrum : Unramified.Eigenvalues.ofTuple leftTuple = D.spectralSystem.eigenvalues v hv
  rightDualSpectrum :
    Unramified.Eigenvalues.ofTuple rightDualTuple = D'.spectralSystem.eigenvalues v hv'

namespace BlockSwapSphericalParameters

variable {D D'} {v : FinitePlace F} {hv : v ∉ D.exceptional} {hv' : v ∉ D'.exceptional}

theorem nonempty : Nonempty (BlockSwapSphericalParameters D D' v hv hv') := by
  obtain ⟨α, hα⟩ := Unramified.Eigenvalues.ofTuple_surjective (r + 1)
    (D.spectralSystem.eigenvalues v hv)
  obtain ⟨β, hβ⟩ := Unramified.Eigenvalues.ofTuple_surjective (t + 1)
    (D'.spectralSystem.eigenvalues v hv')
  exact ⟨⟨Units.mk0 _ (LocalField.uniformizer_ne_zero (FiniteCompletion F v)),
    LocalField.ord_uniformizer (FiniteCompletion F v), α, β, hα, hβ⟩⟩

/-- The rectangular spherical kernel for the specified Satake tuples and uniformizer. -/
def kernel (d : BlockSwapSphericalParameters D D' v hv hv') (s : ℂ) : Rect v → ℂ :=
  localBlockSwapSphericalSection v d.ord_uniformizer d.leftTuple d.rightDualTuple s

theorem kernel_add_integral (d : BlockSwapSphericalParameters D D' v hv hv') (s : ℂ)
    (X Y : Rect v) (hY : ∀ i j, Y i j ∈ v.adicCompletionIntegers F) :
    d.kernel s (X + Y) = d.kernel s X :=
  localBlockSwapSphericalSection_add_integral v d.ord_uniformizer d.leftTuple d.rightDualTuple s X Y hY

end BlockSwapSphericalParameters

/-- A single right half-plane makes every cross ratio contractive at the common
unramified places, for every enumeration of their Satake spectra. -/
theorem exists_blockSwapCrossRatioBound :
    ∃ σ : ℝ, ∀ (s : ℂ), σ < s.re →
      ∀ (v : FinitePlace F) (hv : v ∉ D.exceptional) (hv' : v ∉ D'.exceptional)
        (d : BlockSwapSphericalParameters D D' v hv hv') (i : Fin (r + 1)) (j : Fin (t + 1)),
        ‖(d.leftTuple i : ℂ) * d.rightDualTuple j * spectralPoint (residueCardinality v) s‖ < 1 := by
  obtain ⟨A, hA⟩ := exists_hasSatakeBound_presentation T D
  obtain ⟨B, hB⟩ := exists_hasSatakeBound_presentation T' D'
  refine ⟨A + B, fun s hs v hv hv' d i j => ?_⟩
  have hα := hA v hv (d.leftTuple i) (d.leftSpectrum ▸ mem_ofTuple d.leftTuple i)
  have hβ := hB v hv' (d.rightDualTuple j) (d.rightDualSpectrum ▸ mem_ofTuple d.rightDualTuple j)
  have hq : (1 : ℝ) < residueCardinality v := by
    exact_mod_cast (two_le_residueCardinality v : 1 < residueCardinality v)
  rw [norm_mul, norm_mul, norm_spectralPoint]
  calc
    _ ≤ (residueCardinality v : ℝ) ^ A * (residueCardinality v : ℝ) ^ B *
          (residueCardinality v : ℝ) ^ (-s.re) := by gcongr
    _ = (residueCardinality v : ℝ) ^ (A + B - s.re) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), sub_eq_add_neg]
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (sub_neg.mpr hs)

/-- At all finite places outside the common exceptional set, the spherical
kernels are integrable and give the local Euler-factor ratios on one right
half-plane. -/
theorem exists_localBlockSwapSphericalFactors {S : Finset (FinitePlace F)}
    (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S) :
    ∃ σ : ℝ, ∀ (s : ℂ), σ < s.re →
      ∀ (v : {v : FinitePlace F // v ∉ S})
        (d : BlockSwapSphericalParameters D D' v.1 (fun h => v.2 (hD h)) (fun h => v.2 (hD' h))),
        Integrable (d.kernel s) (localBlockSwapMeasure r t v.1) ∧
        (∫ X, d.kernel s X ∂localBlockSwapMeasure r t v.1) =
          partialEulerFactor D D' hD hD' v s / partialEulerFactor D D' hD hD' v (s + 1) := by
  obtain ⟨σ, hσ⟩ := exists_blockSwapCrossRatioBound D D'
  refine ⟨σ, fun s hs v d => ?_⟩
  have hb := hσ s hs v.1 _ _ d
  refine ⟨integrable_localBlockSwapSphericalSection v.1 d.ord_uniformizer _ _ s hb, ?_⟩
  rw [BlockSwapSphericalParameters.kernel,
    integral_localBlockSwapSphericalSection v.1 d.ord_uniformizer _ _ s hb]
  simp only [partialEulerFactor, d.leftSpectrum, d.rightDualSpectrum]

end Langlands.Global.GeneralLinearResidual
