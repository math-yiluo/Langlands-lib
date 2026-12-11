import Langlands.BaseChange.Unitary.SimilitudeFixedComponentAdjoint
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.Shimura.Unitary.AntidiagonalIwasawa
import Langlands.Representation.Whittaker.Iwasawa

/-! # Iwasawa decomposition of unramified unitary similitude groups

Every similitude becomes upper triangular in every coefficient field after right
multiplication by an element of the hyperspecial subgroup. -/

noncomputable section

set_option autoImplicit false

open Matrix Topology Langlands.Shimura

namespace Langlands.BaseChange.Unitary

universe u v r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The adjoint at a coordinate only depends on the matrix at the conjugate coordinate. -/
theorem adjoint_apply_congr {x y : C.unitary.R} {w : C.unitary.W}
    (h : x (C.unitary.bar w) = y (C.unitary.bar w)) : C.adjoint x w = C.adjoint y w := by
  ext i j
  rw [C.adjoint_entry, C.adjoint_entry, h]

private theorem ringEquivCast_entry (x : C.unitary.R) {w₁ w₂ : C.unitary.W} (e : w₁ = w₂)
    (i j : Fin n) :
    RingEquiv.cast (R := C.unitary.B) e (x w₁ i j) = x w₂ i j := by
  subst e
  rfl

/-- If the conjugate coordinate of `x` is upper triangular, so is the adjoint at `w`. -/
theorem isUpperTriangular_adjoint {x : C.unitary.R} {w : C.unitary.W}
    (hx : (x (C.unitary.bar w)).IsUpperTriangular) : (C.adjoint x w).IsUpperTriangular := by
  intro i j hij
  rw [C.adjoint_entry]
  have : x (C.unitary.bar w) j.rev i.rev = 0 := hx (Fin.rev_lt_rev.mpr hij)
  rw [this, map_zero]

section Fixed

variable [NeZero n] {w : C.unitary.W} (h : C.unitary.bar w = w)

omit [NeZero n] in
include h in
private theorem single_adjoint_adjoint (Y : Matrix (Fin n) (Fin n) (C.unitary.B w)) :
    AntidiagonalCartan.adjoint Fin.revPerm (C.unitary.fixedConj w h).toRingHom
      (AntidiagonalCartan.adjoint Fin.revPerm (C.unitary.fixedConj w h).toRingHom Y) = Y := by
  classical
  have hX : (Pi.single w Y : C.unitary.R) w = Y := Pi.single_eq_same (M := fun w => Matrix (Fin n) (Fin n) (C.unitary.B w)) w Y
  have h2 := C.adjoint.involutive (Pi.single w Y : C.unitary.R)
  have h3 := congrFun h2 w
  rw [C.adjoint_fixed _ h, C.adjoint_fixed _ h, hX] at h3
  exact h3

theorem fixedConj_fixedConj_of_neZero (a : C.unitary.B w) :
    C.unitary.fixedConj w h (C.unitary.fixedConj w h a) = a := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have := congrFun (congrFun (C.single_adjoint_adjoint h (Matrix.diagonal fun _ => a)) i) i
  simpa [AntidiagonalCartan.adjoint_apply, Matrix.diagonal_apply] using this

theorem valuation_fixedConj_le_one_of_neZero {a : C.unitary.B w}
    (ha : ValuativeRel.valuation (C.unitary.B w) a ≤ 1) :
    ValuativeRel.valuation (C.unitary.B w) (C.unitary.fixedConj w h a) ≤ 1 := by
  classical
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let X : C.unitary.R := Pi.single w (Matrix.diagonal fun _ => a)
  have hX : X ∈ C.unitary.order := by
    intro w' k l
    by_cases hw : w' = w
    · subst hw
      change ValuativeRel.valuation _ (X w' k l) ≤ 1
      simp only [X, Pi.single_eq_same, Matrix.diagonal_apply]
      split_ifs
      · exact ha
      · simp
    · change ValuativeRel.valuation _ (X w' k l) ≤ 1
      simp [X, Pi.single_eq_of_ne hw]
  have hY := C.unitary.involution_mem_order hX w i.rev i.rev
  change ValuativeRel.valuation _ (C.adjoint X w i.rev i.rev) ≤ 1 at hY
  rw [C.adjoint_fixed X h, AntidiagonalCartan.adjoint_apply] at hY
  simpa [X, Pi.single_eq_same, Matrix.diagonal_apply] using hY

end Fixed

/-- If the conjugate coordinate of `x` is upper triangular, so is the twist `σ(x)⁻¹` at `w`. -/
theorem isUpperTriangular_twist {x : C.H} {w : C.unitary.W}
    (hx : (x.val (C.unitary.bar w)).IsUpperTriangular) :
    ((C.unitary.twist x).val w).IsUpperTriangular := by
  have hinv : (x⁻¹ : C.H).val (C.unitary.bar w) = (x.val (C.unitary.bar w))⁻¹ :=
    (Matrix.inv_eq_right_inv (congrFun x.mul_inv (C.unitary.bar w))).symm
  have : Invertible (x.val (C.unitary.bar w)) :=
    (MulEquiv.piUnits x (C.unitary.bar w)).invertible
  have h1 : ((x⁻¹ : C.H).val (C.unitary.bar w)).IsUpperTriangular := by
    rw [hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hx
  exact C.isUpperTriangular_adjoint (x := (x⁻¹ : C.H).val) h1

private theorem scalarMatrix_eq_smul (s : S) (w : C.unitary.W) :
    C.scalarMatrix s w = C.scalar s w • (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem isUpperTriangular_scalarMatrix_mul (s : S) {w : C.unitary.W}
    {X : Matrix (Fin n) (Fin n) (C.unitary.B w)} (hX : X.IsUpperTriangular) :
    (C.scalarMatrix s w * X).IsUpperTriangular := by
  rw [C.scalarMatrix_eq_smul, Matrix.smul_mul, Matrix.one_mul]
  intro i j hij
  rw [Matrix.smul_apply, hX hij, smul_zero]

/-- Iwasawa decomposition: every similitude becomes upper triangular in every coordinate after
right multiplication by an element of the hyperspecial subgroup. -/
theorem exists_mem_K_upperTriangular [IsTopologicalRing S] [T2Space S] [NeZero n] (g : C.G) :
    ∃ k ∈ C.K.subgroup, ∀ w, ((C.matrixUnit (g * k)).val w).IsUpperTriangular := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin C.unitary.W
  let x : C.H := C.matrixUnit g
  let ν : Sˣ := C.multiplier g
  have hg : x * C.adjoint.units x = AlgebraInvolution.scalarUnits ν :=
    (C.adjoint.mem_similitudes_iff_units g.val).mp g.property
  have hGL : ∀ w, ∃ a ∈ GeneralLinear.Iwasawa.integralRange
      (ValuativeRel.valuation (C.unitary.B w)) n,
      (MulEquiv.piUnits x w * a).val.IsUpperTriangular := fun w =>
    GeneralLinear.Iwasawa.exists_mul_upperTriangular _ n _
  choose a ha hau using hGL
  have hfix : ∀ w (h : C.unitary.bar w = w), ∃ B : Matrix (Fin n) (Fin n) (C.unitary.B w),
      AntidiagonalCartan.IntegralIsometry (ValuativeRel.valuation (C.unitary.B w)) Fin.revPerm
        (C.unitary.fixedConj w h).toRingHom B ∧ (x.val w * B).IsUpperTriangular := by
    intro w h
    have hμ : C.scalar ν w ≠ 0 :=
      ((ν.isUnit.map C.scalar).map (Pi.evalRingHom (fun w => C.unitary.B w) w)).ne_zero
    refine AntidiagonalIwasawa.antidiagonalIwasawa (fun a => C.fixedConj_fixedConj_of_neZero h a)
      (fun a ha => C.valuation_fixedConj_le_one_of_neZero h ha) (x.val w) hμ ?_
    have h1 := congrFun (congrArg Units.val hg) w
    change x.val w * C.adjoint x.val w = C.scalarMatrix ν w at h1
    rw [C.adjoint_fixed _ h] at h1
    rw [h1, C.scalarMatrix_eq_smul]
  choose Bf hBf hBfu using hfix
  let A : C.H := MulEquiv.piUnits.symm a
  let A' : C.H := C.unitary.twist A
  let kw : ∀ w, (Matrix (Fin n) (Fin n) (C.unitary.B w))ˣ := fun w =>
    if h : C.unitary.bar w = w then
      ⟨Bf w h, AntidiagonalCartan.adjoint Fin.revPerm (C.unitary.fixedConj w h).toRingHom (Bf w h),
        (hBf w h).2, mul_eq_one_comm.mp (hBf w h).2⟩
    else if e w < e (C.unitary.bar w) then a w else MulEquiv.piUnits A' w
  let k : C.H := MulEquiv.piUnits.symm kw
  have hkv (w : C.unitary.W) : k.val w = (kw w).val := rfl
  have kfix (w : C.unitary.W) (h : C.unitary.bar w = w) : (kw w).val = Bf w h := by
    simp only [kw]
    rw [dite_eq_left h]
  have klt (w : C.unitary.W) (h : C.unitary.bar w ≠ w) (hlt : e w < e (C.unitary.bar w)) :
      (kw w).val = A.val w := by
    simp only [kw]
    rw [dite_eq_right h, ite_eq_left hlt]
    rfl
  have kgt (w : C.unitary.W) (h : C.unitary.bar w ≠ w) (hlt : ¬ e w < e (C.unitary.bar w)) :
      (kw w).val = A'.val w := by
    simp only [kw]
    rw [dite_eq_right h, ite_eq_right hlt]
    rfl
  have hbb (w : C.unitary.W) : C.unitary.bar (C.unitary.bar w) = w := C.unitary.bar_involutive w
  have hne (w : C.unitary.W) (h : C.unitary.bar w ≠ w) :
      C.unitary.bar (C.unitary.bar w) ≠ C.unitary.bar w := by
    rw [hbb]; exact Ne.symm h
  have hA : A ∈ C.unitary.KH.subgroup := by
    constructor
    · intro w i j
      obtain ⟨y, hy⟩ := ha w
      change (a w).val i j ∈ _
      rw [← hy]
      exact (y.val i j).property
    · intro w i j
      obtain ⟨y, hy⟩ := ha w
      change ((a w)⁻¹).val i j ∈ _
      rw [← hy, ← map_inv]
      exact ((y⁻¹).val i j).property
  have hA' : A' ∈ C.unitary.KH.subgroup := (C.unitary.twist_mem_KH_iff A).mpr hA
  have hAA : A' = (C.adjoint.units A)⁻¹ := Units.ext rfl
  have hk : k * C.adjoint.units k = 1 := by
    apply Units.ext
    funext w
    change k.val w * C.adjoint k.val w = 1
    by_cases h : C.unitary.bar w = w
    · rw [C.adjoint_fixed _ h, hkv, kfix w h]
      exact (hBf w h).2
    · by_cases hlt : e w < e (C.unitary.bar w)
      · have hb : k.val (C.unitary.bar w) = A'.val (C.unitary.bar w) := by
          rw [hkv, kgt _ (hne w h) (by rw [hbb]; exact lt_asymm hlt)]
        rw [C.adjoint_apply_congr hb, hkv, klt w h hlt]
        have h2 : C.adjoint A'.val = (A⁻¹ : C.H).val := by
          show C.adjoint (C.adjoint (A⁻¹ : C.H).val) = _
          exact C.adjoint.involutive _
        rw [h2]
        exact congrFun A.mul_inv w
      · have hb : k.val (C.unitary.bar w) = A.val (C.unitary.bar w) := by
          have hlt' : e (C.unitary.bar w) < e w :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun he => h (e.injective he))
          rw [hkv, klt _ (hne w h) (by rw [hbb]; exact hlt')]
        rw [C.adjoint_apply_congr hb, hkv, kgt w h hlt]
        change (A' * C.adjoint.units A).val w = 1
        rw [hAA, inv_mul_cancel]
        rfl
  have hkG : (k, (1 : Sˣ)) ∈ C.adjoint.similitudes :=
    (C.adjoint.mem_similitudes_iff_units _).mpr (by rw [map_one]; exact hk)
  let kG : C.G := ⟨(k, 1), hkG⟩
  have hord : k.val ∈ C.unitary.order := by
    intro w i j
    rw [hkv]
    by_cases h : C.unitary.bar w = w
    · rw [kfix w h]
      exact (hBf w h).1 i j
    · by_cases hlt : e w < e (C.unitary.bar w)
      · rw [klt w h hlt]
        exact hA.1 w i j
      · rw [kgt w h hlt]
        exact hA'.1 w i j
  refine ⟨kG, (C.mem_K_iff kG).mpr ⟨hord, ?_⟩, fun w => ?_⟩
  · have hinv : k⁻¹ = C.adjoint.units k := inv_eq_of_mul_eq_one_right hk
    change (k⁻¹).val ∈ _
    rw [hinv]
    exact C.unitary.involution_mem_order hord
  · rw [map_mul]
    change (x.val w * k.val w).IsUpperTriangular
    rw [hkv]
    by_cases h : C.unitary.bar w = w
    · rw [kfix w h]
      exact hBfu w h
    · by_cases hlt : e w < e (C.unitary.bar w)
      · rw [klt w h hlt]
        exact hau w
      · have hlt' : e (C.unitary.bar w) < e w :=
          lt_of_le_of_ne (not_lt.mp hlt) (fun he => h (e.injective he))
        rw [kgt w h hlt]
        have hx : x = AlgebraInvolution.scalarUnits ν * C.unitary.twist x :=
          (eq_mul_inv_iff_mul_eq.mpr hg).trans (congrArg _ (Units.ext rfl))
        have hxA : x * A' = AlgebraInvolution.scalarUnits ν * C.unitary.twist (x * A) := by
          rw [map_mul, ← mul_assoc, ← hx]
        change (x * A').val w |>.IsUpperTriangular
        rw [hxA]
        refine C.isUpperTriangular_scalarMatrix_mul ν (C.isUpperTriangular_twist ?_)
        have := hau (C.unitary.bar w)
        change (x.val (C.unitary.bar w) * A.val (C.unitary.bar w)).IsUpperTriangular
        exact this

end SimilitudeModel

end Langlands.BaseChange.Unitary
