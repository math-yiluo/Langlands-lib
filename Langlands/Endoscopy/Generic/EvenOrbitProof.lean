import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.Endoscopy.Generic.EvenLowerRankProof
import Langlands.Endoscopy.Generic.SplitStabilizerUnimodularProof

/-! # The matrix volume criteria for even orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal

theorem evenOrbit : EvenOrbitStatement := by
  intro F _ _ _ _ _ m d G _ _ _ _ x H
  let _ := evenAdjoint m d
  have hb := EvenLowerRank.gram_unit m d
  have hs := EvenLowerRank.gram_symm m d
  constructor
  · intro _ _ _ dh _
    exact matrixStabilizerUnimodular (gram m d) G (lieSpace m d) hb (.inl hs)
      (fun _ h => h.1) (fun _ hg hd => ⟨hg,hd⟩) (fun _ => Iff.rfl) (fun _ _ => rfl) x dh
  · intro hx
    exact matrixModulus (gram m d) G (lieSpace m d) hb (.inl hs)
      (fun _ h => h.1) (fun _ hg hd => ⟨hg,hd⟩) (fun _ => Iff.rfl) (fun _ _ => rfl) x hx

end Langlands.Endoscopy.Generic
