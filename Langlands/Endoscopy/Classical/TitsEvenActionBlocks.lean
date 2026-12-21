import Langlands.Endoscopy.Classical.TitsEvenActionMatrix
import Langlands.Endoscopy.Classical.TitsSplitBCActionProof

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even.Chart

open EvenOrthogonal (Cuts)
open SplitBC.LeviBlocks
open SplitBC (blockPos middlePos last_le)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {n : ℕ} {a : Signed n} {c d : Cuts n} {B : BlockMap c d}
  {K : Type u} [Field K]

variable (K) in
def delta (a : Signed n) (j : J n) : K :=
  if h : j.val < n then if a.flip ⟨j.val,h⟩ then -1 else 1 else 1

variable (K) in
theorem coeff_delta (a : Signed n) (j : J n) :
    coeff .symplectic K a j * delta K a j = coeff .even K a j := by
  unfold coeff delta
  simp only [Kind.dim, SplitBC.size]
  split_ifs <;> simp_all [leading]

variable (K) in
def S (a : Signed n) : Matrix (J n) (J n) K := matrix .symplectic K a

variable (K) in
theorem matrix_delta [CharZero K] (a : Signed n) :
    S K a * Matrix.diagonal (delta K a) =
      (N K a).val := by
  ext i j
  rw [Matrix.mul_diagonal, N_apply]
  change (if Q a j = i then coeff .symplectic K a j else 0) * _ = _
  split <;> simp [coeff_delta]

theorem delta_block (ha : BC.Corresponds B a) (t : d.ends) (i : Fin (c.width (B.perm t))) :
    delta K a (blockPos .sp c (B.perm t) i) = if B.sign t = 0 then 1 else -1 := by
  have hi := blockPos_lt_end (b := .sp) c (B.perm t) i
  have h := (blockPos_lt_last (b := .sp) c (B.perm t) i).trans_le (last_le c)
  rw [delta, dite_eq_left h]
  simp [(ha.2.1 t ⟨_, h⟩ (Nat.le_add_right _ _) hi).2]

theorem delta_middle (ha : BC.Corresponds B a) (z : J (n - c.last)) :
    delta K a (middlePos .sp c z) = 1 := by
  unfold delta
  split
  · rename_i h
    rw [(ha.2.2 ⟨_, h⟩ (Nat.le_add_right _ _)).2]; rfl
  · rfl

theorem delta_rev (a : Signed n) (s : Cell c) :
    delta K a (blockPos .sp c s.1 s.2).rev = 1 := by
  have h := (blockPos_lt_last (b := .sp) c s.1 s.2).trans_le (last_le c)
  rw [delta, dite_eq_right]
  rw [Fin.val_rev]
  change ¬ 2 * n - _ < n
  omega

abbrev glPart (c : Cuts n) (x : c.Blocks K) : G n K := leviHom .sp c K (x, 1)

theorem delta_comm (ha : BC.Corresponds B a) (x : c.Blocks K) :
    Matrix.diagonal (delta K a) * (glPart c x).val =
      (glPart c x).val * Matrix.diagonal (delta K a) := by
  ext i j
  obtain ⟨u, rfl⟩ := cellPos_surjective c i
  obtain ⟨v, rfl⟩ := cellPos_surjective c j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold glPart
  rw [leviHom_apply]
  rcases u with s | z | s <;> rcases v with t | y | t
  · rw [coordMatrix_inl]
    by_cases h : s.1 = t.1
    · obtain ⟨k, i⟩ := s
      obtain ⟨l, j⟩ := t
      change k = l at h; subst l
      obtain ⟨r, rfl⟩ := B.perm.surjective k
      simp only [cellPos, delta_block ha, mul_comm]
    · rw [cellMatrix_apply_ne c x h, mul_zero, zero_mul]
  · exact (mul_zero _).trans (zero_mul _).symm
  · exact (mul_zero _).trans (zero_mul _).symm
  · exact (mul_zero _).trans (zero_mul _).symm
  · simp only [cellPos, delta_middle ha, one_mul, mul_one]
  · exact (mul_zero _).trans (zero_mul _).symm
  · exact (mul_zero _).trans (zero_mul _).symm
  · exact (mul_zero _).trans (zero_mul _).symm
  · simp only [cellPos, delta_rev a s, delta_rev a t, one_mul, mul_one]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
attribute [local instance] SplitBC.padic_charZero

abbrev act (B : BlockMap c d) (x : c.Blocks K) : d.Blocks K :=
  B.act (1 : K ≃ₐ[K] K) (one_mul 1) x

theorem gl_intertwine (ha : BC.Corresponds B a) (x : c.Blocks F.Carrier) :
    N F.Carrier a * glPart c x = glPart d (act B x) * N F.Carrier a := by
  obtain ⟨w, hw, hact⟩ := (BC.actionStatement F .sp n c).1 d B a ha
  have hcast (l r : ℕ) (e : l = r) : cast (congrArg
      (fun j => ↥(SplitBC.points .sp (n - j) F.Carrier)) e) 1 = 1 := by cases e; rfl
  have he := hact x 1
  rw [hcast _ _ ha.1] at he
  have he' := congrArg (fun l => l.val.val) he
  change w.rep.val * glPart c x * w.rep.val⁻¹ = glPart d (act B x) at he'
  have hm := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp he')
  change w.rep.val.val = S F.Carrier a at hw
  simp only [Units.val_mul, hw] at hm
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, ← matrix_delta, Matrix.mul_assoc, delta_comm ha,
    ← Matrix.mul_assoc, hm, Matrix.mul_assoc]

end Langlands.Endoscopy.ClassicalTits.Even.Chart
