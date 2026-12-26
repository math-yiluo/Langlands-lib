import Langlands.Endoscopy.Generic.SignedExpansion
import Langlands.Endoscopy.Generic.SignedTestsProof
import Langlands.Endoscopy.Generic.SignedConeProof
import Langlands.Endoscopy.Generic.TwistedHoweProof
import Langlands.Endoscopy.Generic.TwistedNormProof
import Langlands.HarmonicAnalysis.HaarLine.Quotient

/-! # Applying Fourier dilation in signed exponential coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open GeneralLinear HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter
open Tempered NormedSpace Whittaker MulAction ECR
open scoped _root_.Topology NNReal
universe h w

private theorem rescaleGroup {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {T : Type} [TopologicalSpace T] [MulAction H T] {x : T} {D : Distribution T}
    (h : QuotientOrbital ν x D) {c : ℝ≥0} (hc : 0 < c) : QuotientOrbital (c • ν) x D := by
  obtain ⟨mQ,bQ,μ,⟨mH,bH,mulH,ds,hds,hds',hcomp⟩,hint,heval⟩ := h
  have hscale := hcomp.smul_smul hc.ne' hc.ne'
  rw [div_self hc.ne',one_smul] at hscale
  exact ⟨mQ,bQ,μ,⟨mH,bH,mulH,c • ds,Measure.IsHaarMeasure.nnreal_smul ds hc.ne',
    inferInstance,hscale⟩,hint,heval⟩

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 2400000 in
theorem signedExpansion : SignedExpansionStatement.{h,w} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _
    H _ _ _ _ _ _ _ _ _ _ _ σ hσ n ψ i z G
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  intro θ U χ X Y m δ τ r N ι he hfix hi hr ha hz μ _ _ ν _ _ dT hfin hq
  obtain ⟨hθ,_,hcomm,hδ,hτ,V,f,β,hs,hn,t,c,P,u,hV,hV1,hconj,hf,hf1,hfv,hfe,hβ,ht,
    hc,hhaar,hright,hpush,hfib,hu,tests⟩ :=
    signedTests.{h,0,0} σ hσ n ψ i z ι he hfix hi hr ha hz μ ν dT
  have hq' : ∀ v ∈ N, ∃ D, QuotientOrbital (c • ν) v D := by
    intro v hv
    obtain ⟨D,hD⟩ := hq v hv
    exact ⟨D,rescaleGroup hD hc⟩
  obtain ⟨b,p,O,fo,Γ,r₀,_,hdata,hΓ⟩ :=
    signedCone (c • ν) σ hσ n ι i z he hfix hi hr ha hz hfin hq'
  refine ⟨hθ,hcomm,hδ,hτ,V,f,β,hs,hn,t,c,P,u,hV,hV1,hconj,hf,hf1,hfv,hfe,hβ,ht,
    hc,hhaar,hright,hpush,hfib,hu,?_⟩
  intro W _ _ ρ adm A Z D hZ hhowe hbound
  obtain ⟨v,hv,Q,K,hK,hQ,B,hB,hchart⟩ := hbound
  have ht2 : Tendsto (fun j => (↑(t j ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val,zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  have hw := HoweGerm.bounded _ hhowe hK hQ (t := fun j => t j ^ 2) ht2
  have hker : twistedDifferences μ θ ≤ LinearMap.ker D := twistedDifferences_le_ker μ ρ adm A
  have hι : ∀ j, θ (ι j) = ι j := fun j => (hfix _).mpr ⟨j,rfl⟩
  obtain ⟨a,d,hgerm⟩ := twistedHowe ψ hs hn dT μ (c • ν) θ ι V P v D Γ f p t Z
    hθ he.continuous hι hV.isOpen hconj hpush hv hker hf hZ ht hΓ ⟨Q,K,hK,hQ,hw,B,hB,hchart⟩
  obtain ⟨s,_,hdata',heq,hreg,hlow,hli,hiso⟩ := tests (Γ.withCoefficients a d) r₀ hdata
  refine ⟨O,fo,normalizeSignedTerm (Γ.withCoefficients a d) r₀ s,r₀,hdata',hreg,hlow,hli,?_,hiso⟩
  intro v' hv'
  obtain ⟨L,hL,hL'⟩ := (heq D).mpr (hgerm u hu)
  refine ⟨L,hL,fun φ hφ => ?_⟩
  let q := chartTransport f φ
  have hid : P u q = Hecke.TestFunction.pullback (twistedTranslation θ 1) (P u q) := by
    ext x
    change P u q x = P u q (1 * x * (θ 1)⁻¹)
    simp
  have hd := hker (twistedPush μ (c • ν) θ ι V P hθ he.continuous hι hV.isOpen hconj hpush
    v' u q q 1 (P u q) 1 hv' (by rw [one_mul,hu]) hid (fun _ _ => rfl))
  rw [one_smul,LinearMap.mem_ker,map_sub,sub_eq_zero] at hd
  exact hd.trans (hL' φ hφ)

end Langlands.Endoscopy.Generic
