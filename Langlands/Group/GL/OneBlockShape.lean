import Langlands.Group.GL.Blocks
import Langlands.Group.GL.SingleBlock

/-! The positive single-block shape, shared by Levi refinements. -/

namespace Langlands.CuspidalSupport.LeviAdmissibility

open GeneralLinear

/-- The block shape of rank `m` with a single block. -/
def oneBlock (m : ℕ) (hm : 0 < m) : BlockShape m where
  length := 1
  size := fun _ => m
  positive := fun _ => hm
  sum_eq := by simp

end Langlands.CuspidalSupport.LeviAdmissibility

namespace Langlands.Classification.QuotientHom

/-- The one-block Levi embedding is the single coordinate. -/
theorem oneBlock_leviEmbedding {R : Type*} [CommRing R] (m : ℕ) (hm : 0 < m)
    (g : (CuspidalSupport.LeviAdmissibility.oneBlock m hm).Levi R) :
    (CuspidalSupport.LeviAdmissibility.oneBlock m hm).leviEmbedding R g =
      g ⟨0, Nat.one_pos⟩ := by
  apply Units.ext
  ext a b
  have hidx (i : Fin (CuspidalSupport.LeviAdmissibility.oneBlock m hm).length) (x : Fin m) :
      (CuspidalSupport.LeviAdmissibility.oneBlock m hm).index i x = x :=
    Fin.ext ((CuspidalSupport.LeviAdmissibility.oneBlock m hm).singleBlock_index_val rfl i x)
  have h := (CuspidalSupport.LeviAdmissibility.oneBlock m hm).leviEmbedding_apply_same R g ⟨0, Nat.one_pos⟩ a b
  rw [hidx, hidx] at h
  exact h

end Langlands.Classification.QuotientHom
