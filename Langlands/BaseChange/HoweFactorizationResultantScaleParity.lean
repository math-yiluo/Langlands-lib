import Langlands.ClassFieldTheory.Local.NormOrderProof
import Langlands.LocalField.Canonical
import Mathlib.Data.Int.ModEq

/-! # Parity of the scale term in a Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) L K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private theorem ramificationIndex_mul_ord_norm_from_intermediate
    (E D : IntermediateField F.Carrier K.Carrier) (z : D) :
    let TE := (intermediatePadicField F K E).canonicalTopologicalData
    let TD := (intermediatePadicField F K D).canonicalTopologicalData
    (TD.ramificationIndex : ℤ) * TE.ord (Algebra.norm E (z : K.Carrier)) =
      (TE.ramificationIndex : ℤ) * Module.finrank E K.Carrier * TD.ord z := by
  let EP := intermediatePadicField F K E
  let DP := intermediatePadicField F K D
  let TE := EP.canonicalTopologicalData
  let TD := DP.canonicalTopologicalData
  let TK := K.canonicalTopologicalData
  change (TD.ramificationIndex : ℤ) * TE.ord (Algebra.norm E (z : K.Carrier)) = _
  have hn := LocalClassField.residueDegree_mul_ord_relative_norm EP K TE TK (z : K.Carrier)
  have hr := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap DP K TD TK z
  change (TD.ramificationIndex : ℤ) * TK.ord (z : K.Carrier) =
    (TK.ramificationIndex : ℤ) * TD.ord z at hr
  have hd : (TK.ramificationIndex : ℤ) * TK.residueDegree =
      (TE.ramificationIndex : ℤ) * TE.residueDegree * Module.finrank E K.Carrier := by
    exact_mod_cast (show TK.ramificationIndex * TK.residueDegree =
        TE.ramificationIndex * TE.residueDegree * Module.finrank E K.Carrier by
      rw [TK.ramificationIndex_mul_residueDegree, TE.ramificationIndex_mul_residueDegree,
        Module.finrank_mul_finrank (Padic p) E K.Carrier])
  apply mul_left_cancel₀ (show (TE.residueDegree : ℤ) ≠ 0 by
    exact_mod_cast TE.residueDegree_pos.ne')
  linear_combination (TD.ramificationIndex : ℤ) * hn + (TK.residueDegree : ℤ) * hr +
    TD.ord z * hd

/-- In the scale term of the resultant order, a norm order multiplied by the
matrix rank is congruent modulo two to the order in the scale field multiplied
by the same rank. -/
def HoweFactorizationResultantScaleParityStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E D : IntermediateField F.Carrier K.Carrier) (z : D),
    let TF := F.canonicalTopologicalData
    let TE := (intermediatePadicField F K E).canonicalTopologicalData
    let TD := (intermediatePadicField F K D).canonicalTopologicalData
    let m := Module.finrank E K.Carrier
    TF.ramificationIndex = TE.ramificationIndex →
    (m : ℤ) * TE.ord (Algebra.norm E (z : K.Carrier)) ≡
      (m : ℤ) * TD.ord z [ZMOD 2]

/-- Proof of `HoweFactorizationResultantScaleParityStatement`. -/
theorem howeFactorizationResultantScaleParity :
    HoweFactorizationResultantScaleParityStatement.{u, v} := by
  intro p _ F K _ _ _ E D z TF TE TD m he
  let DP := intermediatePadicField F K D
  let s := TE.ord (Algebra.norm E (TD.uniformizer : K.Carrier))
  let a := TD.ord (algebraMap F.Carrier D TF.uniformizer)
  have hs : (TD.ramificationIndex : ℤ) * s = (TE.ramificationIndex : ℤ) * m := by
    have h := ramificationIndex_mul_ord_norm_from_intermediate F K E D TD.uniformizer
    change (TD.ramificationIndex : ℤ) * s =
      (TE.ramificationIndex : ℤ) * m * TD.ord TD.uniformizer at h
    rwa [TD.ord_uniformizer, mul_one] at h
  have ha : (TF.ramificationIndex : ℤ) * a = TD.ramificationIndex := by
    have h := LocalClassField.ramificationIndex_mul_ord_relative_algebraMap
      F DP TF TD TF.uniformizer
    simpa only [TF.ord_uniformizer, mul_one] using h
  have hm : a * s = (m : ℤ) := by
    apply mul_left_cancel₀ (show (TF.ramificationIndex : ℤ) ≠ 0 by
      exact_mod_cast TF.ramificationIndex_pos.ne')
    rw [← mul_assoc, ha, hs, he]
  have hz : TE.ord (Algebra.norm E (z : K.Carrier)) = s * TD.ord z := by
    apply mul_left_cancel₀ (show (TD.ramificationIndex : ℤ) ≠ 0 by
      exact_mod_cast TD.ramificationIndex_pos.ne')
    rw [← mul_assoc, hs]
    exact ramificationIndex_mul_ord_norm_from_intermediate F K E D z
  have hsq : s * s ≡ s [ZMOD 2] := by
    have h : (s ≡ 0 [ZMOD 2]) ∨ (s ≡ 1 [ZMOD 2]) := Int.emod_two_eq_zero_or_one s
    rcases h with h | h
    · exact (by simpa only [mul_zero] using h.mul h : s * s ≡ 0 [ZMOD 2]).trans h.symm
    · exact (by simpa only [mul_one] using h.mul h : s * s ≡ 1 [ZMOD 2]).trans h.symm
  calc
    (m : ℤ) * TE.ord (Algebra.norm E (z : K.Carrier)) = (a * TD.ord z) * (s * s) := by
      rw [hz, ← hm]
      ring
    _ ≡ (a * TD.ord z) * s [ZMOD 2] := hsq.mul_left _
    _ = (m : ℤ) * TD.ord z := by rw [← hm]; ring

end Langlands.BaseChange
