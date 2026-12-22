import Langlands.Endoscopy.Rigid.TateNakayamaStatement
import Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra
import Langlands.Endoscopy.Rigid.TorusKernelDivision

/-! # Uniqueness of Kaletha's isomorphism `Ȳ_{+,tor} → H¹(u → W)` for tori (Kaletha 2016, §4.2) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

/-- §4.2: two families `ι`, `ι'` of maps `Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)` with the
properties of `IsKalethaTorusFamily` agree on every valid object. -/
theorem torusIsomorphismUniquenessStatement : TorusIsomorphismUniquenessStatement.{u} := by
  intro F K _ _ _ _ inv hinv W _ iota iota' hiota hiota' X hX y
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have := hinv.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact TorusFamily.eq_of_restrict_eq_of_division hiota hiota'
    (fun X hX y a b ha hb =>
      restrictCocycle_eq_of_isKalethaTorusFamily hinv hiota hiota' X hX y a b ha hb)
    (fun X hX N hN => exists_division X hX N hN) X hX (exponent_ybarPlusTor_pos X hX) y

end Langlands.Endoscopy.Rigid
