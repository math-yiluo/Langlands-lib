import Langlands.Endoscopy.Classification.OrderedLevi

namespace Langlands.Endoscopy.Classification.PacketTable.Transfers

theorem orderedInduction : OrderedInductionStatement := by
  intro W _ _ K B D x s Y hr hp hd p z T U hU f hf t ht
  apply hU _ (hp p f hf)
  intro γ
  obtain ⟨c, h₁, h₂⟩ := hd p z γ
  rw [h₁ f hf, h₂ t]
  exact Finsupp.sum_congr fun δ _ => congrArg (_ * ·) ((hr f hf t).mp ht δ)

end Langlands.Endoscopy.Classification.PacketTable.Transfers
