import Langlands.BaseChange.Unitary.SimilitudeQuadraticExtension
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers

/-! # Multiplier-one groups for a quadratic scalar extension -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

open Langlands.Shimura

namespace Langlands.BaseChange.Unitary

variable {n : ℕ}

/-- The kernel of the multiplier with its subspace topology. -/
def SimilitudeModel.kernelEquivUnitary {S : Type*} [CommRing S] [TopologicalSpace S]
    (C : SimilitudeModel S n) : C.multiplier.ker ≃ₜ* C.unitary.G where
  toMulEquiv := C.unitaryEquivKernel.symm
  continuous_toFun := (C.continuous_matrixUnit.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

namespace QuadraticUnitaryCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (Q : QuadraticUnitaryCoordinates F n)

/-- Separate the two copies of the matrix group. -/
def pair : Q.double.H ≃ₜ* Q.U.H × Q.U.H := by
  let e : Q.double.R ≃ₜ Q.U.R × Q.U.R :=
    { toFun := fun x => (fun w => x (0,w), fun w => x (1,w))
      invFun := fun y p => if p.1 = 0 then y.1 p.2 else y.2 p.2
      left_inv := by
        intro x
        funext ⟨i,w⟩
        fin_cases i <;> rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_pi fun w => continuous_apply (0,w)).prodMk
        (continuous_pi fun w => continuous_apply (1,w))
      continuous_invFun := by
        apply continuous_pi
        rintro ⟨i,w⟩
        fin_cases i
        · exact (continuous_apply w).comp continuous_fst
        · exact (continuous_apply w).comp continuous_snd }
  exact (Units.mapContinuousMulEquiv (ContinuousMulEquiv.mk' e (fun _ _ => rfl))).trans
    (ContinuousMulEquiv.mk' Homeomorph.prodUnits (map_mul MulEquiv.prodUnits))

theorem pair_twist (g : Q.double.H) : Q.pair (Q.double.twist g) =
    (Q.U.twist (Q.pair g).2, Q.U.twist (Q.pair g).1) := by
  apply Prod.ext <;> apply Units.ext <;> funext w <;> rfl

theorem snd_eq_twist (g : Q.double.G) : (Q.pair g.val).2 = Q.U.twist (Q.pair g.val).1 := by
  have h := Q.pair_twist g.val
  rw [Q.double.twist_coe_G] at h
  exact congrArg Prod.snd h

private theorem pair_lift_mem (x : Q.U.H) : Q.pair.symm (x, Q.U.twist x) ∈ Q.double.G := by
  apply (Q.double.mem_G_iff _).mpr
  apply Q.pair.injective
  rw [Q.pair_twist, Q.pair.apply_symm_apply, Q.U.twist_twist]

/-- A fixed element is uniquely determined by its first coordinate. -/
def doubleUnitaryEquiv : Q.double.G ≃ₜ* Q.U.H where
  toFun g := (Q.pair g.val).1
  invFun x := ⟨Q.pair.symm (x, Q.U.twist x), Q.pair_lift_mem x⟩
  left_inv g := by
    apply Subtype.ext
    apply Q.pair.injective
    exact (Q.pair.apply_symm_apply _).trans (Prod.ext rfl (Q.snd_eq_twist g).symm)
  right_inv x := congrArg Prod.fst (Q.pair.apply_symm_apply (x, Q.U.twist x))
  map_mul' g h := congrArg Prod.fst (map_mul Q.pair g.val h.val)
  continuous_toFun := (Q.pair.continuous.comp continuous_subtype_val).fst
  continuous_invFun := (Q.pair.symm.continuous.comp
    (continuous_id.prodMk Q.U.continuous_twist)).subtype_mk _

/-- The upper group at multiplier one identifies with the old linear group. -/
def linearEquiv : Q.upper.multiplier.ker ≃ₜ* Q.U.H :=
  Q.upper.kernelEquivUnitary.trans Q.doubleUnitaryEquiv

theorem pair_matrixUnit (y : Q.upper.multiplier.ker) :
    Q.pair (Q.upper.matrixUnit y.val) = (Q.linearEquiv y, Q.U.twist (Q.linearEquiv y)) :=
  Prod.ext rfl (Q.snd_eq_twist (Q.upper.kernelEquivUnitary y))

theorem pair_ambientAction (g : Q.double.H) :
    Q.pair (Q.datum.ambientAction g) = ((Q.pair g).2, (Q.pair g).1) := by
  apply Prod.ext
  · apply Units.ext
    funext w i j
    exact Q.coefficientAction_apply (fun p => g.val p i j) 0 w
  · apply Units.ext
    funext w i j
    exact Q.coefficientAction_apply (fun p => g.val p i j) 1 w

theorem pair_ambientExtend (g : Q.U.H) : Q.pair (Q.datum.ambientExtend g) = (g, g) := by
  apply Prod.ext <;> apply Units.ext <;> funext w <;> rfl

variable [NeZero n]

theorem linearEquiv_action (y z : Q.upper.multiplier.ker)
    (h : z.val = Q.datum.action y.val) : Q.linearEquiv z = Q.U.twist (Q.linearEquiv y) := by
  change (Q.pair (Q.upper.matrixUnit z.val)).1 = _
  rw [h, Q.datum.action_matrixUnit, Q.pair_ambientAction, Q.pair_matrixUnit]

omit [NeZero n] in
theorem mem_KH_iff (g : Q.double.H) : g ∈ Q.double.KH.subgroup ↔
    (Q.pair g).1 ∈ Q.U.KH.subgroup ∧ (Q.pair g).2 ∈ Q.U.KH.subgroup := by
  constructor
  · intro h
    exact ⟨⟨fun w => h.1 (0,w), fun w => h.2 (0,w)⟩,
      ⟨fun w => h.1 (1,w), fun w => h.2 (1,w)⟩⟩
  · rintro ⟨h, k⟩
    constructor
    · rintro ⟨i,w⟩
      fin_cases i
      · exact h.1 w
      · exact k.1 w
    · rintro ⟨i,w⟩
      fin_cases i
      · exact h.2 w
      · exact k.2 w

theorem linearEquiv_mem_KH (y : Q.upper.multiplier.ker) :
    Q.linearEquiv y ∈ Q.U.KH.subgroup ↔ y.val ∈ Q.upper.K.subgroup := by
  change _ ↔ Q.upper.matrixUnit y.val ∈ Q.double.KH.subgroup
  rw [Q.mem_KH_iff, Q.pair_matrixUnit]
  simp only [Q.U.twist_mem_KH_iff, and_self]

theorem pair_norm (y : Q.upper.multiplier.ker) :
    Q.pair (Q.upper.matrixUnit (Q.datum.norm y.val)) =
      (Q.U.norm (Q.linearEquiv y), Q.U.twist (Q.linearEquiv y) * Q.linearEquiv y) := by
  rw [Q.datum.norm_matrixUnit]
  change Q.pair (orderedNorm Q.datum.ambientAction (1 + 1) (Q.upper.matrixUnit y.val)) = _
  rw [orderedNorm_succ, orderedNorm_succ _ 0, orderedNorm_zero, pow_zero, pow_one,
    MulAut.one_apply, one_mul, map_mul, Q.pair_ambientAction, Q.pair_matrixUnit]
  rfl

/-- On the two multiplier-one groups the relative norm condition reduces to
linear conjugacy to the quadratic twisted norm in the original coordinates. -/
theorem isNormOf_iff (x : Q.base.multiplier.ker) (y : Q.upper.multiplier.ker) :
    Q.datum.IsNormOf x.val y.val ↔
      ∃ h : Q.U.H, MulAut.conj h (Q.base.matrixUnit x.val) = Q.U.norm (Q.linearEquiv y) := by
  have hm : Q.datum.base.multiplier x.val = Q.datum.scalarNorm (Q.datum.upper.multiplier y.val) := by
    rw [show Q.datum.upper.multiplier y.val = 1 from y.property, map_one]
    exact x.property
  rw [UnramifiedSimilitudeDatum.IsNormOf, and_iff_right hm, Q.datum.baseChange_matrixUnit]
  have he (k : Q.double.H) :
      MulAut.conj k (Q.datum.ambientExtend (Q.base.matrixUnit x.val)) =
        Q.upper.matrixUnit (Q.datum.norm y.val) ↔
      MulAut.conj (Q.pair k).1 (Q.base.matrixUnit x.val) = Q.U.norm (Q.linearEquiv y) ∧
      MulAut.conj (Q.pair k).2 (Q.base.matrixUnit x.val) =
        Q.U.twist (Q.linearEquiv y) * Q.linearEquiv y := by
    rw [← Q.pair.injective.eq_iff, MulAut.conj_apply, map_mul, map_mul, map_inv,
      Q.pair_ambientExtend, Q.pair_norm, Prod.ext_iff]
    rfl
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(Q.pair k).1, ((he k).mp hk).1⟩
  · rintro ⟨h, hh⟩
    refine ⟨Q.pair.symm (h, (Q.linearEquiv y)⁻¹ * h), (he _).mpr ?_⟩
    rw [Q.pair.apply_symm_apply]
    refine ⟨hh, ?_⟩
    let g := Q.linearEquiv y
    change h * Q.base.matrixUnit x.val * h⁻¹ = g * Q.U.twist g at hh
    change g⁻¹ * h * Q.base.matrixUnit x.val * (g⁻¹ * h)⁻¹ = Q.U.twist g * g
    calc
      _ = g⁻¹ * (h * Q.base.matrixUnit x.val * h⁻¹) * g := by group
      _ = _ := by rw [hh, inv_mul_cancel_left]

end QuadraticUnitaryCoordinates

end Langlands.BaseChange.Unitary
