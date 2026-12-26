import Langlands.Endoscopy.Tempered.EvenNilFiniteStatement
import Langlands.Endoscopy.Tempered.SplitNilFiniteProof
import Langlands.Endoscopy.Generic.EvenLowerRankProof

/-! # Determinant-one conjugacy for arbitrary discriminant -/

namespace Langlands.Endoscopy.EvenOrthogonal
open Generic

/-- Apply the finite matrix data directly to special orthogonal orbits. -/
theorem evenNilFinite : EvenNilFiniteStatement := by
  intro F _ _ _ _ _ m d
  let _ := evenAdjoint m d
  apply Tempered.NilFrame.finite (gram m d) (EvenLowerRank.gram_unit m d)
    (Or.inl (EvenLowerRank.gram_symm m d))
    (fun z : {z : lieSpace m d // IsNilpotent z.val} => z.val.val)
    (fun z => z.property) (fun z => z.val.property)
  intro x y g hi hd hg
  apply MulAction.orbit_eq_iff.mpr
  refine ⟨⟨g,hi,hd⟩,Subtype.ext ?_⟩
  change g.val * y.val.val * (g⁻¹).val = x.val.val
  rw [← hg,mul_assoc,Units.mul_inv,mul_one]

end Langlands.Endoscopy.EvenOrthogonal
