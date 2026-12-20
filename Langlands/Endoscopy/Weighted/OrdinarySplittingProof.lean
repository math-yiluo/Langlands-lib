import Langlands.Endoscopy.Weighted.OrdinarySplitting

/-! # Ordinary splitting by parabolic descent of the two face integrals -/

namespace Langlands.Endoscopy.Weighted

/-- Split the product integral at each intermediate Levi and descend the selected faces. -/
theorem ordinarySplitting : OrdinarySplittingStatement := by
  intro Place ι _ _ _ E _ _ _ P D T B C J hB hC htotal hkeep hremove L
  obtain ⟨S⟩ := SplittingFaces.nonempty (T L).root (T L).levi
  rw [htotal L, HeightBlock.total_split S (T L).root (T L).levi (hB L) (hC L)]
  simp only [mul_assoc]
  refine (T L).sum _ _ ?_
  intro A K hd
  obtain ⟨ha, hk, -⟩ := (D.d_ne_zero_iff L A K).mp hd
  obtain ⟨hQ, hA, hQ', hK⟩ := S.faces (T L).root (T L).levi
    ((T L).mem.mpr ha) ((T L).mem.mpr hk) (by rwa [(T L).coeff ha hk])
  rw [hkeep L A ha _ hQ hA, hremove L K hk _ hQ' hK]

end Langlands.Endoscopy.Weighted
