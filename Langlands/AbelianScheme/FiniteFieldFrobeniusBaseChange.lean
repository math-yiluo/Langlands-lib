import Langlands.AbelianScheme.ConnectedEtaleRationalHomDescentProof
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra

/-! # Finite-field Frobenius under scalar extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

local notation "baseMap" K:max L:max => Spec.map (CommRingCat.ofHom (algebraMap K L))

variable {F L : Type u} [Field F] [Field L]
variable [Finite F] [Algebra F L]

/-- The genuine Frobenius of a finite-field model, viewed over an extension
field. The endomorphism is linear over the new base. -/
def baseChangedFieldFrobenius (A : AbelianScheme (Spec (.of F))) :
    End ((baseChange (baseMap F L)).obj A) :=
  End.of ((baseChange (baseMap F L)).map (fieldFrobenius A).asHom)

theorem baseChangedFieldFrobenius_pow_asHom (A : AbelianScheme (Spec (.of F))) (n : ℕ) :
    ((baseChangedFieldFrobenius (L := L) A) ^ n).asHom =
      (baseChange (baseMap F L)).map ((fieldFrobenius A) ^ n).asHom := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, End.one_asHom, End.one_asHom, (baseChange (baseMap F L)).map_id]
  | succ n ih =>
    rw [pow_succ', pow_succ', End.mul_asHom, End.mul_asHom, Functor.map_comp, ih]
    rfl

theorem hom_fieldFrobenius_pow (A : AbelianScheme (Spec (.of F))) (n : ℕ) :
    hom ((fieldFrobenius A) ^ n).asHom = A.X.hom.absoluteFrobenius n := by
  induction n with
  | zero => rw [pow_zero, End.one_asHom, hom_id, Scheme.Hom.absoluteFrobenius_zero]
  | succ n ih =>
    rw [pow_succ', End.mul_asHom, hom_comp, ih, hom_fieldFrobenius,
      Scheme.Hom.absoluteFrobenius_add]

set_option backward.isDefEq.respectTransparency false in
/-- Over a finite extension, the cardinality-power Frobenius is the base change
of the original Frobenius raised to the extension degree. -/
theorem baseChange_map_fieldFrobenius_pow [Finite L] (A : AbelianScheme (Spec (.of F))) :
    (baseChange (baseMap F L)).map ((fieldFrobenius A) ^ Module.finrank F L).asHom =
      (fieldFrobenius ((baseChange (baseMap F L)).obj A)).asHom := by
  let b := baseMap F L
  let A₁ := (baseChange b).obj A
  let n := Module.finrank F L
  change (baseChange b).map ((fieldFrobenius A) ^ n).asHom = (fieldFrobenius A₁).asHom
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  change hom ((baseChange b).map ((fieldFrobenius A) ^ n).asHom) =
    hom ((fieldFrobenius A₁).asHom)
  apply pullback.hom_ext
  · rw [ConnectedEtaleRationalHomDescent.hom_baseChange_map_fst,
      hom_fieldFrobenius_pow, hom_fieldFrobenius]
    let e := Nat.log (ringChar F) (Nat.card F)
    have hF : Nat.card F = ringChar F ^ e := FiniteField.ringChar_pow_log_card.symm
    have hL : Nat.card L = ringChar F ^ (e * n) := by
      rw [Module.natCard_eq_pow_finrank (K := F), hF, pow_mul]
    have hc : (ringChar F : Γ(A₁.X.left, ⊤)) = 0 := by
      have h : (ringChar F : L) = 0 := by
        rw [← map_natCast (algebraMap F L), ringChar.Nat.cast_ringChar, map_zero]
      rw [← map_natCast A₁.X.hom.appTop.hom,
        ← map_natCast (Scheme.ΓSpecIso (.of L)).inv.hom, h, map_zero, map_zero]
    rw [A.X.hom.absoluteFrobenius_eq_iterateFrobenius n FiniteField.ringChar_prime
      A.X.hom.natCast_ringChar_eq_zero e hF,
      A₁.X.hom.absoluteFrobenius_eq_iterateFrobenius 1
        (FiniteField.ringChar_prime (k := F)) hc (e * n) hL, mul_one]
    exact Scheme.comp_iterateFrobenius _ (pullback.fst A.X.hom b) _ _ _
  · exact (Over.w (groupHom ((baseChange b).map ((fieldFrobenius A) ^ n).asHom)).hom.hom).trans
      (Over.w (groupHom ((fieldFrobenius A₁).asHom)).hom.hom).symm

end Langlands.AbelianScheme
