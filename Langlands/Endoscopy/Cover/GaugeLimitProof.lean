import Langlands.Endoscopy.Cover.GaugeTransition
import Langlands.Endoscopy.Cover.TorusProof
import Langlands.Endoscopy.Cover.GenuineCorrespondenceProof
import Langlands.Endoscopy.Cover.TitsSystemProof
import Langlands.Endoscopy.Cover.AdmissibleCharacterProof

/-! # The admissible double cover as the limit of the gauge pushouts -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped CategoryTheory.MonObj

universe u v w

/-- Kaletha, Proposition 2.8.1, with evaluation in every gauge. -/
theorem gaugeLimitComparison : GaugeLimitStatement.{u,v,w} := by
  intro F K E _ _ _ _ _ _ _ _ _ _ _ _ T hT hS R _ D P
  obtain ⟨⟨p₀⟩, _, hsys⟩ := titsSystem F K T R D (IsLocallyConstant.of_discrete _)
  have hP := hsys P
  refine ⟨exists_absolutePushouts F K E T hS P hP, ?_⟩
  intro A W _ _ _ π q hsurj hq art hart L hL hI M hM hcompat hd
  have hcov := (torusCover F E T hT).2 W π M hM hd
  have hD := (doubleCover F K T hT hS R D).2.2.2.2.2.1
  have hForm := ChiParameterProof.chiParameter F K T R D W q hsurj art hart
  obtain ⟨⟨χ, hc, hcc⟩, hgen⟩ := genuineCorrespondence F K T hT hS R D
  obtain ⟨J, hJ, _⟩ := (hgen W q hsurj art hart L hL hI).2 P
  obtain ⟨θ, hθ, _⟩ := (admissibleCharacter F K T hT hS R D).1 χ hc hcc
  obtain ⟨C⟩ := hForm.1
  have huniq := fun p => A.existsUnique_comparison hS hq hcompat hJ hcov hP hD p hc hcc hθ C
  choose e he using fun p => (huniq p).exists
  refine ⟨huniq, comparisonTransition e, ?_, comparisonTransition_self e,
    comparisonTransition_comp e, comparisonLimit e p₀, ?_⟩
  · intro p r
    apply A.isGaugeTransition hS hq hForm hP hD e he p r _ hc hcc hθ
    intro s
    rw [sq, ← inv_eq_iff_mul_eq_one, D.gaugeChange_eq, D.signProduct_inv]
  · intro p g hg x
    rw [(huniq p).unique hg (he p)]
    exact comparisonLimit_apply e p₀ p x

end Langlands.Endoscopy.Cover
