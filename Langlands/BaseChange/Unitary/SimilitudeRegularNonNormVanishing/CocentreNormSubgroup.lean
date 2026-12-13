import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.CocentreNorm

/-! # The subgroup of cocentre norms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- In the cocentre equation the two unit coordinates may be compared as ring elements. -/
theorem mem_cocentre_iff (d : C.Mˣ) (c : Sˣ) :
    (d, c) ∈ C.cocentre ↔ (d : C.M) * C.unitary.coefficientConjugation d = C.scalar c ^ n := by
  change d * Units.map C.unitary.coefficientConjugation.toMonoidHom d =
    (Units.map C.scalar.toMonoidHom c) ^ n ↔ _
  have h := Units.ext_iff (u := d * Units.map C.unitary.coefficientConjugation.toMonoidHom d)
    (v := (Units.map C.scalar.toMonoidHom c) ^ n)
  have hr : ((d * Units.map C.unitary.coefficientConjugation.toMonoidHom d : C.Mˣ) : C.M) =
      (d : C.M) * C.unitary.coefficientConjugation d := rfl
  have hs : (((Units.map C.scalar.toMonoidHom c) ^ n : C.Mˣ) : C.M) =
      C.scalar c ^ n := Units.val_pow_eq_pow_val _ _
  rw [hr, hs] at h
  exact h

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

private def cocentreExtendCoordinates : D.base.cocentre →* D.upper.Mˣ × Fˣ where
  toFun p := (Units.map D.coefficientExtend.toMonoidHom p.val.1, p.val.2)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' p q := Prod.ext (map_mul _ p.val.1 q.val.1) rfl

private def cocentreNormCoordinates : D.upper.cocentre →* D.upper.Mˣ × Fˣ where
  toFun p := (orderedNorm (Units.mapEquiv D.coefficientAction.toMulEquiv) D.degree p.val.1,
    D.scalarNorm p.val.2)
  map_one' := Prod.ext (by
    change orderedNorm _ D.degree 1 = 1
    induction D.degree with
    | zero => rfl
    | succ k ih => rw [orderedNorm_succ, ih, map_one, mul_one]) (map_one _)
  map_mul' p q := Prod.ext (by
    change orderedNorm _ D.degree (p.val.1 * q.val.1) =
      orderedNorm _ D.degree p.val.1 * orderedNorm _ D.degree q.val.1
    induction D.degree with
    | zero => simp
    | succ k ih =>
      simp only [orderedNorm_succ, ih, map_mul]
      ac_rfl) (map_mul _ _ _)

/-- The cocentre norm subgroup, described in the common comparison coordinates. -/
def cocentreNormSubgroup : Subgroup D.base.cocentre :=
  D.cocentreNormCoordinates.range.comap D.cocentreExtendCoordinates

@[simp] theorem mem_cocentreNormSubgroup (p : D.base.cocentre) :
    p ∈ D.cocentreNormSubgroup ↔ D.IsCocentreNorm p := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, (congrArg Prod.fst hq).symm, (congrArg Prod.snd hq).symm⟩
  · rintro ⟨q, hd, hc⟩
    exact ⟨q, Prod.ext hd.symm hc.symm⟩

/-- The cocentre character of a torus norm is tested on a cocentre norm. -/
theorem isCocentreNorm_of_torusNorm [NeZero n] (t : D.upper.T) :
    D.IsCocentreNorm (D.base.cocentreProjection (D.torusNorm t).val) :=
  D.isCocentreNorm_of_isNormOf (D.isNormOf_of_norm_eq (D.baseChange_torusNorm t).symm)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
