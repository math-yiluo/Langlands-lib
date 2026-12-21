import Langlands.Endoscopy.Generic.CayleyDescent
import Langlands.Endoscopy.Generic.CayleySliceProof
import Langlands.Endoscopy.Generic.CayleyVolumeProof
import Langlands.Endoscopy.Generic.ProductDensityProof
import Langlands.Endoscopy.Generic.TwistedSliceProof

/-! # Twisted push and fiber identities in Cayley coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
universe g h k

theorem cayleyDescent : CayleyDescentStatement.{g,h,k} := by
  intro G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ θ ι V δ F _ _ K _ _ _ _ n r
    M T _ _ _ _ _ _ _ _ _ _ _ _ A _ _ _ e b ρ i p σ hθ hinv hι hi hf hr hs hv hv' hδ
    hρ hp he0 he1 hb0 hb1 hc hd h1 hm ht hx hact
  have he : ChartAddition F e := ⟨he0, he1, cayleyAddition ρ i p e hp he0 he1 hc⟩
  let j := i.comp (ContinuousLinearMap.inr F M T)
  let q := (ContinuousLinearMap.snd F M T).comp p
  have hq : Function.LeftInverse q j := by
    intro y
    change (p (i (0,y))).2 = y
    rw [hp (0,y)]
  have hb : ChartAddition F b :=
    ⟨hb0, hb1, cayleyAddition (ρ.comp ι) j q b hq hb0 hb1 hd⟩
  obtain ⟨ω, hω, hvol⟩ := productDensity e b (μ.prod ν) he hb
  have hz : (e.prod b) 0 = 1 := Prod.ext he1 hb1
  apply twistedSlice μ ν θ ι V δ K r ω (e.prod b) hvol hz hθ hinv hι hi hf hr hs hv hv' hδ
  intro m hmV
  obtain ⟨C, L, hC, hL, hval⟩ := hact m hmV
  obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
    cayleySlice θ ι m e b C L ρ i σ hi hρ he hb hc hd h1 hm ht hx hC hL
  refine ⟨fun z => (e (z.1,0), m * b z.2), b, P, Q, ?_, hb1, hP, hQ, hval ▸ hPQ⟩
  change (e 0, m * b 0) = (1, m)
  rw [he1, hb1, mul_one]

end Langlands.Endoscopy.Generic
