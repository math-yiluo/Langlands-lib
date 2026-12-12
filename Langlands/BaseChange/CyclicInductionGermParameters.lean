import Langlands.BaseChange.HoweFactorizationDeterminantOrder
import Langlands.BaseChange.MultiplicationMatrixSlope
import Langlands.BaseChange.PadicMinimalElementParahoricData

/-! # Slope parameters in the elliptic compact germ comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko GeneralLinear Unramified ValuativeRel
open scoped IntermediateField

universe u v

section Fields

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

local notation "L" => F.Carrier
local notation "A" => K.Carrier
local notation "TF" => F.canonicalTopologicalData
local notation "TK" => K.canonicalTopologicalData

/-- In rank less than the residue characteristic, the relative ramification
index is an integer unit in the base field. -/
theorem isUnit_subfieldRamificationIndex_of_finrank_lt
    [Algebra L A] [IsScalarTower (Padic p) L A] [FiniteDimensional L A]
    (h : Module.finrank L A < p) :
    IsUnit (subfieldRamificationIndex L A : (TF).Integers) := by
  let := (TF).residueCharP
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  intro hzero
  have hdiv := (CharP.cast_eq_zero_iff (TF).ResidueField p (subfieldRamificationIndex L A)).mp hzero
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (padicSubfieldRamificationIndex_coprime_of_finrank_lt F K h)) hdiv

/-- In a multiplication chart, determinant order determines the compact slope
for every scaling unit having the prescribed order. -/
def MultiplicationMatrixDetOrderSlopeStatement : Prop :=
  ∀ [Algebra L A] [IsScalarTower (Padic p) L A] [FiniteDimensional L A]
    {n e s : ℕ}, e * s = n → ∀ (B : Module.Basis (Fin n) L A)
    (z : Aˣ) (d : ℤ) (c : Lˣ), (TF).ord (c : L) = -d →
    (TF).ord (determinant (multiplicationMatrix B z) : L) = d * (s : ℤ) →
    multiplicationMatrix B z ∈ compactSlopeSet n c e

theorem multiplicationMatrix_compactSlope_of_detOrder :
    MultiplicationMatrixDetOrderSlopeStatement.{u,v} F K := by
  intro _ _ _ n e s hN B z d c hc ha
  apply multiplicationMatrixSlope p F K B z c e
  have hz := LocalClassField.residueDegree_mul_ord_relative_norm F K TF TK (z : A)
  rw [← determinant_multiplicationMatrix B z, ha] at hz
  have hs := LocalClassField.residueDegree_mul_ord_relative_norm F K TF TK
    (algebraMap L A (c : L))
  rw [Algebra.norm_algebraMap_of_basis B, Fintype.card_fin, ← zpow_natCast,
    (TF).ord_zpow, hc] at hs
  apply mul_left_cancel₀ (show ((TK).residueDegree : ℤ) ≠ 0 by
    exact_mod_cast (TK).residueDegree_pos.ne')
  rw [mul_zero]
  calc
    _ = ((TF).residueDegree : ℤ) * ((n : ℤ) * -d + (e : ℤ) * (d * (s : ℤ))) := by
      linear_combination -hs - (e : ℤ) * hz
    _ = 0 := by
      rw [← hN, Nat.cast_mul]
      ring

end Fields

/-- The reduced slope denominator and partition size are recovered from the
rank and determinant order. -/
theorem cyclicGermParameters_of_detOrder
    {m e s : ℕ} {a d : ℤ} (hm : e * s = m) (hs : 0 < s)
    (ha : a = d * (s : ℤ)) (hd : Int.gcd (e : ℤ) d = 1) :
    s = Nat.gcd m a.natAbs ∧ e = m / Nat.gcd m a.natAbs := by
  have h : Nat.gcd e d.natAbs = 1 := by simpa only [Int.gcd_def, Int.natAbs_natCast] using hd
  have hg : Nat.gcd m a.natAbs = s := by
    rw [← hm, ha, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, h, one_mul]
  exact ⟨hg.symm, by rw [hg, ← hm, Nat.mul_div_cancel _ hs]⟩

#check MultiplicationMatrixDetOrderSlopeStatement.{u,v}

end Langlands.BaseChange
