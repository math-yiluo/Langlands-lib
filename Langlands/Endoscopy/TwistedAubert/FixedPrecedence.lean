import Langlands.Endoscopy.TwistedAubert.ColumnPullback
import Langlands.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.Representation.Twist.AlgebraProof

/-! # Cuspidal columns fixed by pinned pullback have no precedence relations -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear PadicField.TopologicalData
open scoped NNReal
universe u v w
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {n : ℕ}
local notation "D" => E.canonicalTopologicalData
local instance twistTopology : TopologicalSpace E.Carrier := (D).topology
local instance twistTopRing : IsTopologicalRing E.Carrier :=
  NormalizedIntertwining.isTopologicalRing (D)
variable {K : Type w} [Field K] [Algebra K E.Carrier]
    (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1) (hcont : Continuous c)

include hcont in
theorem power_glTwist (r : ℕ) (t : ℝ) :
    ((D).determinantPowerCharacter r t).comp (glTwist c r hc).toMonoidHom =
      (D).determinantPowerCharacter r (-t) := by
  have hi : Continuous c.toRingEquiv.symm := by
    have he : (c.toRingEquiv.symm : E.Carrier → E.Carrier) = c := by
      funext x
      apply c.injective
      exact (c.apply_symm_apply x).trans
        (congrArg (fun e : E.Carrier ≃ₐ[K] E.Carrier => e x) hc).symm
    rw [he]
    exact hcont
  apply MonoidHom.ext
  intro g
  have hσ : (D).determinantNorm r (BaseChange.entrywiseAut c r g) =
      (D).determinantNorm r g := by
    let := (D).valuativeRel
    let := (D).localField
    rw [← Units.val_inj, ← NNReal.coe_inj, (D).determinantNorm_coe, (D).determinantNorm_coe]
    change (D).normalizedAbs ↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map c.toRingEquiv.toRingHom g)) = (D).normalizedAbs _
    rw [Matrix.GeneralLinearGroup.map_det, ← (D).residueNormalizedAbsoluteValue_eq_normalizedAbs,
      ← (D).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact LocalField.residueNormalizedAbsoluteValue_map c.toRingEquiv hcont hi _
  have hθ : (D).determinantNorm r (glTwist c r hc g) = ((D).determinantNorm r g)⁻¹ := by
    rw [glTwist_apply, map_mul, map_mul, map_inv, (D).determinantNorm_inverseTranspose,
      hσ, mul_comm _ (((D).determinantNorm r g)⁻¹), mul_assoc, mul_inv_cancel, mul_one]
  change realPowerCharacter ((D).determinantNorm r) t (glTwist c r hc g) =
    realPowerCharacter ((D).determinantNorm r) (-t) g
  rw [realPowerCharacter_neg, MonoidHom.inv_apply]
  change (positiveUnitsToComplex.comp (Units.map (NNReal.rpowMonoidHom t)))
    ((D).determinantNorm r (glTwist c r hc g)) = _
  rw [hθ, map_inv]
  rfl

set_option maxHeartbeats 1000000 in
include hcont in
theorem fixed_twist_zero (ρ τ : (D).CuspidalDatum.{v,u}) (t : ℝ) (ht : τ = ρ.twist t)
    (A : SupercuspidalRep.{u,v} (F := E.Carrier) (n := ρ.rank))
    (B : SupercuspidalRep.{u,v} (F := E.Carrier) (n := τ.rank))
    (hA : ρ.IsRepresentedBy A) (hB : τ.IsRepresentedBy B)
    (f : A.obj.representation.Equiv
      (A.obj.representation.comp (glTwist c ρ.rank hc).toMonoidHom))
    (g : B.obj.representation.Equiv
      (B.obj.representation.comp (glTwist c τ.rank hc).toMonoidHom)) : t = 0 := by
  subst τ
  let At := SupercuspidalRep.twist ((D).determinantPowerCharacter ρ.rank t)
    ((D).isOpen_ker_determinantPowerCharacter ρ.rank t)
    ((D).ker_determinant_le_ker_determinantPowerCharacter ρ.rank t) A
  have eq : B.isoClass = At.isoClass := by
    change B.isoClass = (D).supercuspidalClassRealPowerTwist ρ.rank t ρ.cls at hB
    change A.isoClass = ρ.cls at hA
    rw [← hA] at hB
    exact hB
  obtain ⟨i⟩ := (SupercuspidalRep.isoClass_eq_iff B At).mp eq
  let e : B.obj.representation.Equiv At.obj.representation :=
    SmoothRep.equivOfIso ((supercuspidalProperty (F := E.Carrier)
      (n := ρ.rank)).ι.mapIso i)
  let θ := (glTwist c ρ.rank hc).toMonoidHom
  let ν := (D).determinantNorm ρ.rank
  have re : (twist (realPowerCharacter ν t) A.obj.representation).Equiv
      (twist (realPowerCharacter ν (-t)) A.obj.representation) := by
    refine (e.symm.trans (g.trans (CuspidalSupport.equivComp e θ))).trans ?_
    have h : At.obj.representation.comp θ =
        twist (realPowerCharacter ν (-t)) (A.obj.representation.comp θ) := by
      change twist (((D).determinantPowerCharacter ρ.rank t).comp θ)
        (A.obj.representation.comp θ) = _
      rw [power_glTwist c hc hcont]
    erw [h]
    exact twistEquiv _ f.symm
  have u := twistEquiv (realPowerCharacter ν (-t)) re
  rw [twist_twist,twist_twist,← realPowerCharacter_add,← realPowerCharacter_add,
    neg_add_cancel,realPowerCharacter_zero,twist_one] at u
  have hz := Langlands.Classification.IntegralTwistFreeness.exponent_eq_zero_of_equiv
    (D) ρ.rank ρ.rank_pos A.obj A.property.2.1 A.property.1 (-t + -t) u
  linarith

namespace GLComplex.Columns
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} {L : Y.Columns}
    {σ : Equiv.Perm (Fin L.shape.length)}

set_option maxHeartbeats 2500000
include hcont in
theorem PairedBy.fixed_not_precedes (hp : L.PairedBy c hc σ) {i j : Fin L.shape.length}
    (hi : σ i = i) (hj : σ j = j) :
    ¬ (E.canonicalTopologicalData.singletonSegment (L.ρ i)).Precedes
      (E.canonicalTopologicalData.singletonSegment (L.ρ j)) := by
  rintro ⟨_,t,ht,he⟩
  have hfi := hp i
  have hfj := hp j
  rw [hi] at hfi
  rw [hj] at hfj
  obtain ⟨_,⟨f⟩⟩ := hfi
  obtain ⟨_,⟨g⟩⟩ := hfj
  have hz := fixed_twist_zero c hc hcont (L.ρ i) (L.ρ j) (t : ℝ) he
    (L.A i) (L.A j) (L.represents i) (L.represents j) f g
  exact (Nat.cast_pos.mpr ht : (0 : ℝ) < t).ne' hz

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
