import Langlands.Endoscopy.Real.CompactBinaryOrbitalStatement
import Langlands.Endoscopy.Real.CompactBinaryPacketProof

/-! # The stabilizer volume in compact binary transfer to a point -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal CompactBinary TraceFormula Multiplicative

/-- The point identity for both outer packet sums holds exactly at the volume
of the twisted stabilizer. With probability Haar measure the transfer is unique at scalar one. -/
theorem compactBinaryOrbital : CompactBinaryOrbitalStatement := by
  intro d hd a ha
  have hr : Real.sqrt (-d.val) ^ 2 = -d.val := Real.sq_sqrt (neg_nonneg.mpr hd.le)
  obtain ⟨e, he, hpacket, _⟩ := compactBinaryPacket.{0} d hd a ha
  refine ⟨e, he, ?_⟩
  intro φ hφ
  obtain ⟨_, hp, hc⟩ := hpacket φ hφ
  constructor
  · obtain ⟨s, hs⟩ := hp (determinant.symm (ofAdd 1))
    refine ⟨s, ?_⟩
    rw [← projection_det, hs, MulEquiv.apply_symm_apply]
    rfl
  intro _ _ _ _ t _ _ _ _ μ _
  constructor
  · obtain ⟨η, hη, hprob, hright, hquot⟩ := he.quotient_exists t μ hr
    exact ⟨η, hη, hprob, hright, he.half t hr η, hquot⟩
  intro η _ _ ν hν
  constructor
  · intro s hs c
    have hdet : determinant (projection φ s) = ofAdd 1 := by
      apply binarySigns.injective
      rw [projection_det, hs]
      rfl
    rw [← he.factor_iff t μ η ν hr hν c]
    constructor
    · intro h f hf
      let v := c * twistedOrbitalIntegral (action 0 d (-1)) t ν f
      exact (hc.2 μ f hf s hdet t v).1.mp (h f hf (fun _ => v) rfl).1
    · intro h f hf F hF
      have hz : F () = _ := Eq.trans hF (h f hf)
      obtain ⟨href, hext⟩ := hc.2 μ f hf s hdet t (F ())
      exact ⟨href.mpr hz, hext.mpr hz⟩
  · intro hprob f hf
    refine ⟨(he.quotient_integral t μ η ν hr hν f hf).1, ?_⟩
    exact ⟨fun _ => 1 * twistedOrbitalIntegral (action 0 d (-1)) t ν f, rfl,
      fun F hF => funext fun _ => hF⟩

end Langlands.Endoscopy.Real
