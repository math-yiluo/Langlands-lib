import Langlands.Stabilization.Local.EpsilonSchwartz

/-! # Schwartz representatives and rational spectrum for ε_M̃, MW VIII.4.4 (6)–(7) -/

namespace Langlands.Stabilization.Local.EpsilonSchwartz

open Schwartz EndoscopicSpectrum EpsilonSpectrum HarmonicAnalysis Epsilon

universe z m n y t r

/-- Transfer the spectral properties through the compact correction, then from the
orbital class to the representative supplied by `Realizes`. -/
theorem realized (hCorr : CorrectionSpectrumStatement.{z,m,n})
    (hCC : ClassCoefficientStatement.{z,m,n}) : RealizedStatement.{z,m,n,y,t} := by
  intro V _ _ Λ hΛ κ coroot M _ _ _ _ _ _ D j O B Y _ p Z _ q X S I IE P θ θE θO ε π hR
  obtain ⟨hreg, -, -, ⟨c, hc⟩, F, hF⟩ := hR
  obtain ⟨hadd, hsub⟩ := hCorr hΛ coroot O π
  refine ⟨fun f hf => hadd (ε f) (θ f.val) (c f) (hc f) hf, ?_, ?_⟩
  · intro hθ f hE hO
    exact hsub (ε f) (θE f.val) (θO f.val) (c f) (by rw [hc f, hθ, LinearMap.sub_apply]) hE hO
  intro f hf
  obtain ⟨hclass, hbi⟩ := hF f
  have hcoeff (T : O.compact.Q →ₗ[ℂ] ℂ) : classCoefficient O T (ε f) =
      heightCoefficient D (T.comp O.compact.kernel.mkQ : Distribution M) (F f) := by
    rw [← hclass]
    exact (hCC O).1 T (F f)
  refine ⟨F f, hclass, hbi, fun i hi => ?_, ?_, fun T hT => ?_⟩
  · have h := hreg f i hi
    rw [← hclass] at h
    exact h
  · rintro _ ⟨T, hT, rfl⟩
    rw [← hcoeff T]
    exact hf.1 T hT
  · obtain ⟨G, hG, hspec⟩ := hf.2 T hT
    refine ⟨G, hG, ?_⟩
    unfold spectralFunction
    rw [← hcoeff T]
    exact hspec

/-- Apply the difference case of `realized` to the map obtained from the geometric data. -/
theorem constructed (hCorr : CorrectionSpectrumStatement.{z,m,n})
    (hCC : ClassCoefficientStatement.{z,m,n}) : ConstructedStatement.{z,m,n,y,t,r} := by
  intro hEM hLD hP hD hEval hEG V _ _ Λ hΛ κ coroot M _ _ _ _ _ _ D j O B Y _ _ p Z _ q X S I IE
    θE θO π G hA hE hO f
  have hR := hEM hLD hP hD hEval hEG (leviChart O) B p q X S I IE G (θE - θO) hA
  obtain ⟨-, hsub, hrep⟩ := realized.{z,m,n,y,t} hCorr hCC hΛ coroot O B p q X S I IE G.param
    (θE - θO) θE θO _ π hR
  obtain ⟨hs, hspan⟩ := hsub rfl f (hE f) (hO f)
  exact ⟨hs, hspan, hrep f hs⟩

/-- The spectral conclusions for both a realization and the constructed map. -/
theorem epsilonSchwartz : EpsilonSchwartzStatement.{z,m,n,y,t,r} :=
  fun hCorr hCC => ⟨realized hCorr hCC, constructed hCorr hCC⟩

end Langlands.Stabilization.Local.EpsilonSchwartz
