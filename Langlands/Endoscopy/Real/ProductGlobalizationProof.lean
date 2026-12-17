import Langlands.Endoscopy.Real.ProductGlobalization

/-! # Synchronizing the auxiliary real components of two product globalizations -/

set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

universe u v w u' v'

/-- The common scale and identification hypotheses give (♭) of AGIKMS E.3
from the two single-field prescriptions. -/
theorem synchronization : SynchronizationStatement.{u,v,w,u',v'} := by
  intro s D P d hd K _ _ _ u H T L _ _ _ t J U hK hL identify common singleK singleL
  have cu : Fintype.card (Away u) = d - 1 := by rw [card_away, hK]
  have ct : Fintype.card (Away t) = d := by rw [card_away, hL, Nat.add_sub_cancel]
  obtain ⟨B, hB⟩ := singleK (by rw [hK]; exact hd)
  obtain ⟨C, hC⟩ := singleL (by rw [hL]; exact hd.trans (Nat.lt_succ_self d))
  obtain ⟨n, hn, hu, ht⟩ := common (max B C)
  obtain ⟨g, hg⟩ := hB n ((le_max_left _ _).trans hn) hu
  obtain ⟨h, hh⟩ := hC n ((le_max_right _ _).trans hn) ht
  obtain ⟨gen, hgen, hχ⟩ := hu.2.2.2
  refine ⟨hd, hK, hL, cu, ct, ?_, n, gen, g, h, hu, ht, hgen, hχ, hg, hh, ?_, ?_⟩
  · rw [ct, cu, Nat.sub_add_cancel hd.le]
  · intro v
    obtain ⟨hv, _, hcentre⟩ := hg.auxiliary v
    exact identify _ _ (P.scaled n) hv hgen (hcentre.trans hχ.symm)
  · intro v
    obtain ⟨hv, _, hcentre⟩ := hh.auxiliary v
    exact identify _ _ (P.scaled n) hv hgen (hcentre.trans hχ.symm)

end Langlands.Endoscopy.Real.ProductGlobalization
