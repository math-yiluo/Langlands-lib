import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagProof

/-! # Standard parabolics of a binary orthogonal group -/

namespace Langlands.Endoscopy.EvenOrthogonal

universe u

/-- In dimension two every standard flag gives the whole special group as its
connected parabolic and Levi, and the whole orthogonal group after extension. -/
theorem binaryParabolic : BinaryParabolicStatement.{u} := by
  intro F _ _ d s
  have hflag (k : ℕ) : flag 0 F k = ⊥ := by simp [flag]
  have hopp (k : ℕ) : oppositeFlag 0 F k = ⊥ := by simp [oppositeFlag]
  have hbot : (form 0 d).siegelParabolic ⊥ = ⊤ := by
    ext g
    simp [EpsilonHermitianForm.mem_siegelParabolic_iff]
  have hb : borel 0 d = ⊤ := by simp [borel, hflag, hbot]
  have hB : standardBorel 0 d = special 0 d := by
    rw [standardBorel, hb, Subgroup.map_top, Subgroup.range_subtype]
  have hT : standardTorus 0 d = special 0 d := by
    simp [standardTorus, hB, hopp, hbot]
  have hN : pairNormalizer 0 d = ⊤ := by
    simp [pairNormalizer, hT, hB, Subgroup.normalizer_eq_top]
  -- In the split case the common flag stabilizer fixes each of the two lines.
  have hline (r : F) (hr : r ^ 2 = d.val) :
      special 0 d ≤ (form 0 d).siegelParabolic (completion 0 r) := by
    intro g hg
    exact ((flagStatement F 0 d).2.2 r hr).2.2.2.2 ⟨g, hg⟩ (by rw [hb]; exact Subgroup.mem_top _)
  have hP : s.connectedP = special 0 d := by
    rw [StandardFlag.connectedP, inf_eq_left]
    refine le_iInf₂ ?_
    rintro V (⟨k, _, rfl⟩ | ⟨r, _, rfl⟩)
    · rw [hflag, hbot]
      exact le_top
    · exact hline r.val r.property
  have hM : s.connectedM = special 0 d := by
    rw [StandardFlag.connectedM, hP, inf_eq_left]
    refine le_iInf₂ ?_
    rintro V (⟨k, _, rfl⟩ | ⟨r, _, rfl⟩)
    · rw [hopp, hbot]
      exact le_top
    · simpa only [oppositeCompletion, completion, hopp, hflag] using
        hline (-r.val) (by rw [neg_sq, r.property])
  have hs : s.Stable := by
    rw [StandardFlag.Stable, hP, Subgroup.normalizer_eq_top]
    exact le_top
  refine ⟨hB, hT, hN, hs, hP, hM, ?_, ?_⟩ <;>
    simp [StandardFlag.parabolic, StandardFlag.levi, StandardFlag.extend, hs, hN]

end Langlands.Endoscopy.EvenOrthogonal
