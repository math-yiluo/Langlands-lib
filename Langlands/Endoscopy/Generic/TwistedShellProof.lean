import Langlands.Endoscopy.Generic.TwistedShell
import Langlands.Endoscopy.Generic.TwistedNormProof
import Langlands.Endoscopy.Generic.TwistedLocalHoweProof
import Langlands.Endoscopy.Generic.TwistedCoordinatesProof
import Langlands.Endoscopy.Generic.TwistedMixedProof
import Langlands.Endoscopy.Generic.TwistedConicProof
import Langlands.Endoscopy.Tempered.ShellDescentProof
import Langlands.Endoscopy.Tempered.TangentAverageProof
import Langlands.Endoscopy.Tempered.ExponentialDirectionProof

/-! # Shell descent for the twisted trace -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered ECR
open scoped _root_.Topology
universe g h u v o k a

set_option maxHeartbeats 1600000 in
theorem twistedShell : TwistedShellStatement.{g,h,u,v,o,k,a} := by
  intro F _ _ _ _ _ ψ M Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ β hs hn B hS hN dY d
    G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ θ ι V δ P v E _ _ π hπ W
    _ _ _ Z _ _ χ e f A _ _ _ i ρ p L O _ D N Θ hB hχ hχg hinv he hf0 hf1 haxis hmove
    heq hfeq hβ hmp hθ hι hi hfix hV hV1 hcV hP hfib hd hv hirr hiY hρ hexp act hp ho hc
    contract hcone hr hl
  have hker := twistedDifferences_le_ker μ π hπ W
  let t : ℕ → Fˣ := fun n => p ^ n
  have ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0) := by simpa [t] using hp
  refine twistedLocalHowe ψ hs hn dY μ ν θ ι V P v Θ D f N t hθ hι hfix hV hcV hP hv hker
    hf0 ht hfeq hβ hmp hcone hr hl ?_
  intro Q hQ R hR
  have hclosed : IsClosed N :=
    isClosed_singleton.preimage (hχ.comp (continuous_const.prodMk continuous_id))
  refine shellDescent p N L L ho hc R hp hclosed hc ho L.zero_mem hR ?_ ?_
  · obtain ⟨r,q,hr0,hreq,hq0,hq1,hq,hU,hdiff⟩ :=
      twistedCoordinates F θ ι e f he hf0 hf1 haxis hmove
    have hm := twistedMixed q e hq0 hq1 he.1 he.2.1 hdiff
    have ht2 : Tendsto (fun n => ((t n ^ 2 : Fˣ) : F)) atTop (𝓝 0) := by
      simpa using ht.pow 2
    exact twistedConic ψ hs hn hS hN dY d μ ν π hπ W.op.toLinearMap χ p θ ι V δ P v
      (fun x => e ((2 : F)⁻¹ • x,0)) r q e f (fun n => t n ^ 2)
      hB hχ hχg hinv hm heq hf0 hf1 hr0 hreq hq hU hθ hι hi hfix hV hV1 hcV hP hfib hd
      hv hker hp ht2 hirr Q hQ
  · refine tangentAverage p N L L ho hc hp ho smul_add ?_
    intro x hx hxN
    obtain ⟨g,hg,hgL⟩ := contract x hx hxN
    refine ⟨g,hg,fun s hsL => ?_⟩
    obtain ⟨u,y,hu,heq'⟩ := hgL s hsL
    exact ⟨u,hu,exponentialDirection i ρ f hiY hρ hf0 hf1 hexp act p hp y x u heq'⟩

end Langlands.Endoscopy.Generic
