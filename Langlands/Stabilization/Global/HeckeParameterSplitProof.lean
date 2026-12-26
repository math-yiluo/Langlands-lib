import Langlands.Stabilization.Global.HeckeParameterSplit

/-! # Proof of the proper terms of the twisted comparison for a nonsimple parameter -/

noncomputable section
set_option autoImplicit false

open Filter
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum

universe u k v i

/-- The proper terms of the twisted comparison for a nonsimple parameter, at
cofinally many levels containing a given global test. -/
theorem heckeParameterSplit : HeckeParameterSplitStatement.{u,k,v,i} := by
  intro hCor hLevels hDesc hTerm hSum hComp hSplit hFR hJoint hOrd hDisc
    F _ _ K _ _ _ A N Z _ _ P E B I R L hB
  have hP := hCor hLevels hDesc hTerm hSum hComp P
  obtain ⟨C, R', C', hE, hS, -⟩ := hP.2.1 B I R L hB
  refine ⟨C, R', C', hE, hS, ?_⟩
  intro D _ _ _ _ _ κ H _ _ ψ hs hn Q hQ f
  have ht : 0 ≤ P.t ψ := hP.1 ψ
  refine (hQ.and_eventually (Z.eventually_atLevel hLevels f)).mono ?_
  rintro V ⟨⟨J, hJ, hA, hd⟩, fV, hf⟩
  have hc := (hSplit hFR hJoint hOrd hLevels hDisc Z H V J (P.t ψ) (I (P.t ψ))
    (R (P.t ψ)) (C (P.t ψ)) hA (hB.trace _ ht) (hE.trace _ ht) id (P.c ψ)).1
  exact ⟨fV, J, hf, hJ, H.properOnly_of_comparison P J B C C' hS ψ hs hd hn hc fV⟩

end Langlands.Stabilization.Global
