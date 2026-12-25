import Langlands.Endoscopy.Generic.UnitaryProjection
import Langlands.Endoscopy.Generic.SignedShiftProof
import Langlands.Endoscopy.Generic.SignedTraceProof

/-! # Restriction of the triangular projection and the bracket -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open UnitaryRegular Tempered.TraceCartan Shimura.KottwitzDual
open scoped _root_.Matrix
namespace UnitaryProjection

theorem mem {F : Type} [Field F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) (Extension a)) :
    X ∈ lieSpace a n ↔ signedAdjoint (conjugation a) n X = -X := by
  let E := Extension a
  let J := signedAntidiagonal n E
  let M := (X.map (conjugation a))ᵀ
  have hc : J * J * M = M * (J * J) := by
    rw [show J * J = _ from signedAntidiagonal_mul_self n E]
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq
  have hJ : J * Jᵀ = 1 := signedAntidiagonal_mul_transpose _ _
  have h : J * signedAdjoint (conjugation a) n X = M * J := by
    change J * (J * M * Jᵀ) = _
    rw [← mul_assoc, ← mul_assoc, hc, mul_assoc M, mul_assoc J, hJ, mul_one]
  change M * J + J * X = 0 ↔ _
  rw [← h, ← mul_add]
  constructor
  · intro he
    have he' := congrArg (Jᵀ * ·) he
    rw [← mul_assoc, show Jᵀ * J = 1 from signedAntidiagonal_transpose_mul _ _,
      one_mul, mul_zero] at he'
    exact eq_neg_of_add_eq_zero_left he'
  · intro he
    rw [he, neg_add_cancel, mul_zero]

private theorem shift (n : ℕ) (E : Type) [Field E] :
    opposite n E = oppositeUnitShift (n+1) E := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [opposite, upper, Matrix.sum_apply, oppositeUnitShift]
  | succ i =>
    cases j using Fin.lastCases with
    | last => simp [opposite, upper, Matrix.sum_apply, oppositeUnitShift, Nat.ne_of_lt i.isLt]
    | cast j =>
      change upper (fun _ : Fin n => (1 : E)) j.castSucc i.succ =
        if i.val + 1 = j.val + 1 then 1 else 0
      simp [upper, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm, Fin.val_inj]

end UnitaryProjection

set_option maxHeartbeats 800000 in
theorem unitaryProjection : UnitaryProjectionStatement := by
  intro F _ _ a _ n c E Y β S
  let σ := conjugation a
  have hσ : σ * σ = 1 := by
    ext x : 1
    exact star_star x
  have hY := UnitaryProjection.mem a (n+1)
  obtain ⟨hZ, hp, ht, hP, hSP, hker, hz, hpol⟩ := signedShift σ n
  obtain ⟨_, hmul, _, _, _, _, _, _, _, htr⟩ := signedTrace σ hσ (n+1)
  let x : Y := ⟨oppositeUnitShift (n+1) E, (hY _).mpr hZ⟩
  have hbr (m y : Y) : m.val * y.val - y.val * m.val ∈ Y := by
    rw [hY, map_sub, hmul, hmul, (hY _).mp m.property, (hY _).mp y.property,
      neg_mul_neg, neg_mul_neg, neg_sub]
  let B : Y →ₗ[F] Y →ₗ[F] Y := LinearMap.mk₂ F
    (fun m y => (⟨m.val * y.val - y.val * m.val, hbr m y⟩ : Y))
    (by intros; apply Subtype.ext; simp only [Submodule.coe_add, add_mul, mul_add, add_sub_add_comm])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower, smul_mul_assoc,
      mul_smul_comm, smul_sub])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_add, mul_add, add_mul, add_sub_add_comm])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower, mul_smul_comm,
      smul_mul_assoc, smul_sub])
  let b : Y →+ Y →+ Y := AddMonoidHom.mk' (fun m => (B m).toAddMonoidHom)
    (by intro u v; ext w : 1; exact LinearMap.congr_fun (map_add B u v) w)
  let d := B x
  let P := strictUpperProjection F E (n+1)
  let q : Module.End F Y := (P.comp Y.subtype).codRestrict Y (by
    intro m
    change P m.val ∈ Y
    rw [hY, hSP, (hY _).mp m.property, map_neg])
  have hβ (m y : Y) :
      β m y = (c : F) * (Algebra.trace F E (Matrix.trace (m.val * y.val)) / 2) := rfl
  have hd (m y : Y) : β (d m) y = β x (B m y) := by
    rw [hβ, hβ]
    exact congrArg (fun r : F => (c : F) * (r / 2)) (htr x.val m.val y.val)
  refine ⟨hY, x, b, d, q, (UnitaryProjection.shift n E).symm, rfl,
    ⟨n+1,(hp _).mpr le_rfl⟩, fun h => Nat.not_succ_le_self _ ((hp n).mp h),
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_, hd,
    fun m => Subtype.ext (hP m.val), ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hβ]
    exact congrArg (fun r : E => (c : F) * (Algebra.trace F E r / 2)) (ht y.val)
  · intro m y
    have h : B m y = -B y m := Subtype.ext (neg_sub _ _).symm
    rw [hd, hd, h, map_neg]
  · intro m y
    rw [hd, hd, hβ, hβ]
    exact congrArg (fun r : E => (c : F) * (Algebra.trace F E r / 2)) (hpol m.val y.val)
  · intro z h
    have he : x.val * z.val - z.val * x.val = 0 := congrArg Subtype.val h
    exact Subtype.ext (hker z.val (sub_eq_zero.mp he))
  · intro z h
    have he : Matrix.trace (x.val * z.val) = 0 := hz z.val (congrArg Subtype.val h)
    rw [hβ, he, map_zero, zero_div, mul_zero]

end Langlands.Endoscopy.Generic
