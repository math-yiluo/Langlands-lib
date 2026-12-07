import Langlands.Shimura.Unitary.HarrisCompactTensorDiscreteSeries
import Langlands.Shimura.Unitary.HarrisBallHighestFunctional
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests
import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter
import Langlands.Representation.Archimedean.RightVermaCharacter

/-! # Central scalars of the compact-place tensor product at each matrix place

See the paired Markdown.
-/

noncomputable section

open Matrix Langlands.Representation.GLHighestWeight Langlands.Archimedean
open Langlands.Archimedean.VermaGL

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## The ball derivative depends only on the distinguished coordinate -/

section BallGeneral

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

/-- The complexified Lie action on weighted polynomials vanishes on elements whose
coordinate at the distinguished place is zero. -/
theorem ballPolynomialLieAction_eq_zero {Y : HarrisUnitaryLieAlgebra (r + 1) I}
    (hY : Y.matrices d = 0) : ballPolynomialLieAction W τ hτ hW (d := d) Y = 0 := by
  obtain ⟨n, q, T, hT⟩ := id hτ
  suffices h : ballPolynomialLieAction W τ hτ hW (d := d) Y =
      ballPolynomialLieAction W τ hτ hW (d := d) 0 by
    rw [h, map_zero]
  apply ballPolynomialDomain_linear_ext W
  intro p v
  apply Subtype.ext
  have h1 := ballPolynomialComplexDerivative_apply_polynomial W τ hτ hW (d := d) Y q T hT p v
  have h0 := ballPolynomialComplexDerivative_apply_polynomial W τ hτ hW (d := d) 0 q T hT p v
  have hm : Y.matrices d = (0 : HarrisUnitaryLieAlgebra (r + 1) I).matrices d := hY
  rw [hm] at h1
  exact h1.trans h0.symm

variable [FiniteDimensional ℂ F] [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)

theorem ballUnitaryCompactFiniteLieAction_apply (Y : HarrisUnitaryLieAlgebra (r + 1) I)
    (v : (continuousFinite (ballUnitaryCompactAction W τ hτ hW (d := d))).toSubmodule) :
    ballUnitaryCompactFiniteEquiv W τ hτ hW (d := d) hirr
        (ballUnitaryCompactFiniteLieAction W τ hτ hW (d := d) hirr Y v) =
      ballPolynomialLieAction W τ hτ hW (d := d) Y
        (ballUnitaryCompactFiniteEquiv W τ hτ hW (d := d) hirr v) :=
  (ballUnitaryCompactFiniteEquiv W τ hτ hW (d := d) hirr).apply_symm_apply _

theorem ballUnitaryCompactFiniteLieAction_eq_zero {Y : HarrisUnitaryLieAlgebra (r + 1) I}
    (hY : Y.matrices d = 0) : ballUnitaryCompactFiniteLieAction W τ hτ hW (d := d) hirr Y = 0 := by
  refine LinearMap.ext fun v =>
    (ballUnitaryCompactFiniteEquiv W τ hτ hW (d := d) hirr).injective ?_
  refine (ballUnitaryCompactFiniteLieAction_apply W τ hτ hW hirr Y v).trans ?_
  refine (LinearMap.congr_fun (ballPolynomialLieAction_eq_zero W τ hτ hW hY) _).trans ?_
  exact (LinearMap.zero_apply _).trans
    ((LinearEquiv.map_zero _).symm.trans (congrArg _ (LinearMap.zero_apply _).symm))

end BallGeneral

/-! ## Matrix units at a reversed place -/

theorem matrices_harrisMatrixPlaceLie_single {n : ℕ} {I : Type*} [DecidableEq I] (i : I)
    (p q : Fin n) :
    (KottwitzReal.harrisMatrixPlaceLie n I i (Matrix.single p q 1)).matrices =
      Pi.single i (Matrix.single p.rev q.rev 1) := by
  change (Pi.single i ((Matrix.single p q (1 : ℂ)).submatrix Fin.revPerm.symm Fin.revPerm.symm) :
    I → Matrix (Fin n) (Fin n) ℂ) = _
  congr 1
  simp

private theorem finRotate_symm_zero (m : ℕ) : (finRotate (m + 2)).symm 0 = Fin.last (m + 1) :=
  (finRotate (m + 2)).symm_apply_eq.mpr (finRotate_last (n := m + 1)).symm

private theorem finRotate_castSucc {m : ℕ} (i : Fin (m + 1)) :
    finRotate (m + 2) i.castSucc = i.succ :=
  Fin.ext (congrArg Fin.val (finRotate_of_lt (n := m + 1) i.isLt))

private theorem last_ne_castSucc {n : ℕ} (i : Fin n) : Fin.last n ≠ i.castSucc :=
  (Fin.castSucc_ne_last i).symm

private theorem finRotate_symm_succ {m : ℕ} (i : Fin (m + 1)) :
    (finRotate (m + 2)).symm i.succ = i.castSucc :=
  (finRotate (m + 2)).symm_apply_eq.mpr (finRotate_castSucc i).symm

/-! ## The right weight of the ball highest functional -/

section RightWeight

variable {m : ℕ} (wt : Fin (m + 2) → ℤ)

/-- The weights by which the diagonal matrix units, taken in the rotated order
`m + 1, 0, 1, …, m`, act on the ball highest functional: the negative-line weight first,
then the positive-block weights in reversed order. -/
def harrisBallRightWeight (p : Fin (m + 2)) : ℂ :=
  Fin.cases (harrisBallNegativeWeight wt : ℂ) (fun i => (harrisBallPositiveWeight wt i.rev : ℂ)) p

@[simp] theorem harrisBallRightWeight_zero :
    harrisBallRightWeight wt 0 = (harrisBallNegativeWeight wt : ℂ) := rfl

@[simp] theorem harrisBallRightWeight_succ (i : Fin (m + 1)) :
    harrisBallRightWeight wt i.succ = (harrisBallPositiveWeight wt i.rev : ℂ) := rfl

/-- For the ball weight `j ↦ -μ (n - 1 - j)`, the shifted right weight has the same central
character as `-μ`. -/
theorem character_harrisBallRightWeight (μ : Fin (m + 2) → ℤ) :
    VermaShifted.character (m + 2) (harrisBallRightWeight (fun j => -μ j.rev)) =
      VermaShifted.character (m + 2) (fun p => -(μ p : ℂ)) := by
  rw [VermaShifted.character_eq_iff]
  refine ⟨(finRotate (m + 2)).symm, fun p => ?_⟩
  cases p using Fin.cases with
  | zero =>
    rw [finRotate_symm_zero, harrisBallRightWeight_zero]
    simp only [harrisBallNegativeWeight, Fin.rev_zero, Fin.val_zero, Fin.val_last]
    push_cast
    ring
  | succ i =>
    rw [finRotate_symm_succ, harrisBallRightWeight_succ]
    simp only [harrisBallPositiveWeight, Fin.rev_succ, Fin.rev_rev, Fin.val_succ,
      Fin.val_castSucc]
    push_cast
    ring

end RightWeight

private instance instNontrivialEuclideanHwDim {r : ℕ} (e : Fin r → ℕ) :
    Nontrivial (EuclideanSpace ℂ (Fin (hwDim (fun _ : Unit => e)))) := by
  let : Nonempty (Fin (hwDim (fun _ : Unit => e))) := Fin.pos_iff_nonempty.mp (hwDim_pos _)
  infer_instance

section Tensor

variable {m : ℕ} (wt : Fin (m + 2) → ℤ) (hwt : Antitone wt)
variable {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable (e : {i : I // i ≠ d} → Fin (m + 2) → ℕ) (c : {i : I // i ≠ d} → ℤ)

local notation "G" => HarrisUnitaryGroup (m + 2) I d
local notation "K" => harrisUnitaryCompact (m + 2) I d
local notation "L" => HarrisUnitaryLieAlgebra (m + 2) I
local notation "I₀" => {i : I // i ≠ d}
local notation "eB" => harrisBallWeightExponents wt
local notation "sB" => harrisBallPositiveWeight wt 0
local notation "kB" => harrisBallNegativeWeight wt
local notation "WB" => ballLeviDualSectionWeight eB sB kB (harrisBallWeightBound wt hwt)
local notation "hWB" => ballLeviDualSectionWeight_apply eB sB kB (harrisBallWeightBound wt hwt)
local notation "τB" => ballLeviDualAction eB sB kB
local notation "hτB" => isRegular_ballLeviDualAction eB sB kB
local notation "DB" => ballPolynomialLieAction WB τB hτB hWB (d := d)
local notation "eqB" => ballUnitaryCompactFiniteEquiv WB τB hτB hWB (d := d)
  (isIrreducibleOnStabilizer_ballLeviDualAction eB sB kB)
local notation "π" => harrisBallDiscreteSeries wt hwt (d := d)
local notation "σ" => harrisCompactPlaceAction e c
local notation "H" => HarrisCompactTensorSpace wt hwt e
local notation "T" => harrisCompactTensorDiscreteSeries wt hwt (d := d) e c
local notation "VB" => (continuousFinite ((π).comp (K).subtype)).toSubmodule
local notation "VT" => (continuousFinite ((T).comp (K).subtype)).toSubmodule
local notation "δ" => harrisCompactTensorLie wt hwt (d := d) e c
local notation "eqT" => matrixTensorFiniteEquiv σ π K
local notation "Q" => harrisCompactPlaceBasis e c
local notation "hv" => (fun k => algebraMap ℚ ℂ (hwVector e k))

theorem harrisBallDiscreteSeriesLie_eq_zero {Y : L} (hY : Y.matrices d = 0) :
    harrisBallDiscreteSeriesLie wt hwt (d := d) Y = 0 :=
  ballUnitaryCompactFiniteLieAction_eq_zero _ _ _ _ _ hY

theorem harrisCompactPlaceLie_eq_zero {Y : L} (hY : ∀ i : I₀, Y.matrices i.val = 0) :
    harrisCompactPlaceLie e c Y = 0 := by
  rw [harrisCompactPlaceLie_apply]
  have h0 : (fun i : I₀ => Y.matrices i.val) = 0 := funext hY
  rw [h0, ← hwTwistLieHom_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- On a vector `(Q *ᵥ v₀) ⊗ w`, with `v₀` the highest vector, an element vanishing at the
distinguished place acts through the eigenvalue of the highest-weight model. -/
theorem harrisCompactTensorLie_apply_hwVector {X : L} (hX : X.matrices d = 0) {s : ℂ}
    (hs : hwTwistLie e c (fun i : I₀ => X.matrices i.val) *ᵥ hv = s • hv) (w : VB) :
    δ X ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) =
      s • (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w) := by
  apply Subtype.ext
  refine PiLp.ext fun i => ?_
  have hb := harrisBallDiscreteSeriesLie_eq_zero wt hwt (d := d) hX
  have hσ : harrisCompactPlaceLie e c X *ᵥ ((Q).val *ᵥ hv) = s • ((Q).val *ᵥ hv) := by
    rw [harrisCompactPlaceLie_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec,
      hs, Matrix.mulVec_smul]
  have hi := congrFun hσ i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  refine (coe_matrixTensorFiniteLie_apply σ π K (harrisCompactPlaceLie e c)
    (harrisBallDiscreteSeriesLie wt hwt) X _ i).trans ?_
  simp only [hb, LinearMap.zero_apply, ZeroMemClass.coe_zero, add_zero]
  simp only [coe_matrixTensorFiniteEquiv_symm_apply, Submodule.coe_smul, PiLp.smul_apply,
    smul_smul, ← Finset.sum_smul]
  congr 1

omit [Fintype I] in
theorem exists_ne_zero_harrisBallFinite : ∃ w : VB, w ≠ 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ballHighestFunctional eB sB kB (harrisBallWeightBound wt hwt) p ≠ 0 := by
    by_contra h
    exact ballHighestFunctional_ne_zero eB sB kB (harrisBallWeightBound wt hwt)
      (LinearMap.ext fun p => not_not.mp fun hp => h ⟨p, hp⟩)
  refine ⟨(eqB).symm p, fun h0 => hp ?_⟩
  rw [((eqB).symm.map_eq_zero_iff).mp h0, map_zero]

omit [Fintype I] in
theorem harrisCompactPlace_matrices_single (j : I₀) (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    (fun i : I₀ => (Pi.single j.val N : I → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) i.val) =
      Pi.single j N := by
  funext i
  by_cases h : i = j
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (Subtype.ext h'))]

/-- A matrix unit `E_pq` with `q ≤ p` at a compact place `j`, after the index reversal, acts on
`(Q *ᵥ v₀) ⊗ w` by the weight of the highest-weight model if `p = q`, and by zero otherwise. -/
theorem harrisCompactTensorLie_place_unit (j : I₀) {p q : Fin (m + 2)} (hpq : q ≤ p) (w : VB) :
    δ (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val (Matrix.single p q 1))
        ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) =
      (if p = q then (((hwWeight e j p.rev : ℤ) + c j : ℤ) : ℂ) else 0) •
        (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w) := by
  have hm := matrices_harrisMatrixPlaceLie_single (n := m + 2) (I := I) j.val p q
  apply harrisCompactTensorLie_apply_hwVector wt hwt e c
  · rw [hm]
    exact Pi.single_eq_of_ne (fun h => j.2 h.symm) _
  · rw [hm, harrisCompactPlace_matrices_single, hwTwistLie_mulVec_hwVector e c _ ?_]
    · congr 1
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Pi.single_eq_same]
      split_ifs with h
      · subst h
        rw [Finset.sum_eq_single p.rev (fun k _ hk => by simp [Ne.symm hk])
          (by simp)]
        simp
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [Matrix.single_apply, ite_eq_right, mul_zero]
        rintro ⟨h1, h2⟩
        exact h (Fin.rev_injective (h1.trans h2.symm))
    · intro i a b hba
      by_cases hi : i = j
      · subst hi
        rw [Pi.single_eq_same, Matrix.single_apply, ite_eq_right]
        rintro ⟨ha, hb⟩
        subst ha hb
        exact absurd hpq (not_le.mpr (Fin.rev_lt_rev.mp hba))
      · rw [Pi.single_eq_of_ne hi]
        rfl

theorem harrisCompactTensorLie_place_unit_of_lt (j : I₀) {p q : Fin (m + 2)} (hqp : q < p)
    (w : VB) :
    δ (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val (Matrix.single p q 1))
        ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) = 0 :=
  ((harrisCompactTensorLie_place_unit wt hwt e c j hqp.le w).trans
    (congrArg (fun a : ℂ => a • (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w))
      (by simp [ne_of_gt hqp]))).trans (zero_smul ℂ _)

theorem harrisCompactTensorLie_place_unit_self (j : I₀) (p : Fin (m + 2)) (w : VB) :
    δ (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val (Matrix.single p p 1))
        ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) =
      (((hwWeight e j p.rev : ℤ) + c j : ℤ) : ℂ) •
        (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w) :=
  (harrisCompactTensorLie_place_unit wt hwt e c j le_rfl w).trans
    (congrArg (fun a : ℂ => a • (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) (by simp))

theorem lift_harrisCompactTensorLie_place_unitU (i : I) (p q : Fin (m + 2)) :
    UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I i)) (unitU (m + 2) p q) =
      δ (KottwitzReal.harrisMatrixPlaceLie (m + 2) I i (Matrix.single p q 1)) := by
  simp only [unitU, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]

/-- At a compact place `j`, if the centre of `U(𝔤𝔩_n(ℂ))` acts on the tensor product by a
scalar, the scalar is the lower Verma character of the reversed highest weight of the model. -/
theorem harrisCompactTensorLie_place_character (j : I₀) (z : VermaGL.center (m + 2)) {s : ℂ}
    (hs : UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val)) z = s • 1) :
    s = VermaShifted.character (m + 2)
      (fun p => (((hwWeight e j p.rev : ℤ) + c j : ℤ) : ℂ)) z := by
  obtain ⟨w, hw⟩ := exists_ne_zero_harrisBallFinite wt hwt (d := d)
  have hx : (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w) ≠ 0 := by
    intro h0
    have h1 : (fun k => ((Q).val *ᵥ hv) k • w) = 0 := ((eqT).symm.map_eq_zero_iff).mp h0
    have hQ : (Q).val *ᵥ hv = 0 :=
      funext fun k => (smul_eq_zero.mp (congrFun h1 k)).resolve_right hw
    have hne : (fun k => algebraMap ℚ ℂ (hwVector e k)) ≠ 0 := hwVector_map_ne_zero e
    apply hne
    rw [← Matrix.one_mulVec hv, ← Units.inv_mul Q, ← Matrix.mulVec_mulVec, hQ,
      Matrix.mulVec_zero]
  have hl (p q : Fin (m + 2)) (hqp : q < p) :
      UniversalEnvelopingAlgebra.lift ℂ
        ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val)) (unitU (m + 2) p q)
        ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) = 0 :=
    (LinearMap.congr_fun (lift_harrisCompactTensorLie_place_unitU wt hwt e c j.val p q) _).trans
      (harrisCompactTensorLie_place_unit_of_lt wt hwt e c j hqp w)
  have hd (p : Fin (m + 2)) :
      UniversalEnvelopingAlgebra.lift ℂ
        ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val)) (unitU (m + 2) p p)
        ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) =
      (((hwWeight e j p.rev : ℤ) + c j : ℤ) : ℂ) •
        (eqT).symm (fun k => ((Q).val *ᵥ hv) k • w) :=
    (LinearMap.congr_fun (lift_harrisCompactTensorLie_place_unitU wt hwt e c j.val p p) _).trans
      (harrisCompactTensorLie_place_unit_self wt hwt e c j p w)
  have h := VermaShifted.character_action (m + 2)
    (fun p => (((hwWeight e j p.rev : ℤ) + c j : ℤ) : ℂ))
    (UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I j.val)))
    ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w)) hl hd z
  have h2 := (LinearMap.congr_fun hs ((eqT).symm (fun k => ((Q).val *ᵥ hv) k • w))).symm.trans h
  exact smul_left_injective ℂ hx h2

/-! ## The distinguished place -/

/-- On the `K`-finite vectors of the tensor product: the coordinate `i₀`, followed by the
highest functional of the ball model. -/
def harrisCompactTensorHighestFunctional (i₀ : Fin (hwDim e)) : Module.Dual ℂ VT :=
  ((ballHighestFunctional eB sB kB (harrisBallWeightBound wt hwt)).comp (eqB).toLinearMap).comp
    ((LinearMap.proj i₀).comp (eqT).toLinearMap)

local notation "ℓB" => ballHighestFunctional eB sB kB (harrisBallWeightBound wt hwt)
local notation "ℓT" => harrisCompactTensorHighestFunctional wt hwt e c (d := d)

theorem harrisCompactTensorHighestFunctional_ne_zero (i₀ : Fin (hwDim e)) : ℓT i₀ ≠ 0 := by
  intro h0
  apply ballHighestFunctional_ne_zero eB sB kB (harrisBallWeightBound wt hwt)
  refine LinearMap.ext fun p => ?_
  have h1 : (eqT) ((eqT).symm (Pi.single i₀ ((eqB).symm p))) i₀ = (eqB).symm p :=
    (congrFun ((eqT).apply_symm_apply _) i₀).trans (Pi.single_eq_same _ _)
  calc ℓB p = ℓB (eqB ((eqB).symm p)) := congrArg (fun u => ℓB u) ((eqB).apply_symm_apply p).symm
    _ = ℓB (eqB ((eqT) ((eqT).symm (Pi.single i₀ ((eqB).symm p))) i₀)) :=
        congrArg (fun u => ℓB (eqB u)) h1.symm
    _ = ℓT i₀ ((eqT).symm (Pi.single i₀ ((eqB).symm p))) := rfl
    _ = 0 := LinearMap.congr_fun h0 _

theorem matrixTensorFiniteEquiv_harrisCompactTensorLie {X : L}
    (hX : ∀ i : I₀, X.matrices i.val = 0) (v : VT) (k : Fin (hwDim e)) :
    eqT (δ X v) k = harrisBallDiscreteSeriesLie wt hwt (d := d) X (eqT v k) := by
  apply Subtype.ext
  refine (coe_matrixTensorFiniteLie_apply σ π K (harrisCompactPlaceLie e c)
    (harrisBallDiscreteSeriesLie wt hwt) X v k).trans ?_
  simp only [harrisCompactPlaceLie_eq_zero e c hX, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add]

theorem harrisCompactTensorHighestFunctional_comp {X : L}
    (hX : ∀ i : I₀, X.matrices i.val = 0) (i₀ : Fin (hwDim e)) {a : ℂ}
    (ha : (ℓB).comp (DB X) = a • ℓB) : (ℓT i₀).comp (δ X) = a • ℓT i₀ := by
  refine LinearMap.ext fun v => ?_
  have h1 := matrixTensorFiniteEquiv_harrisCompactTensorLie wt hwt e c hX v i₀
  calc (ℓT i₀).comp (δ X) v = ℓB (eqB (eqT (δ X v) i₀)) := rfl
    _ = ℓB (eqB (harrisBallDiscreteSeriesLie wt hwt (d := d) X (eqT v i₀))) :=
        congrArg (fun u => ℓB (eqB u)) h1
    _ = ℓB (DB X (eqB (eqT v i₀))) :=
        congrArg (fun u => ℓB u) (ballUnitaryCompactFiniteLieAction_apply _ _ _ _ _ X _)
    _ = a • ℓB (eqB (eqT v i₀)) := LinearMap.congr_fun ha _
    _ = (a • ℓT i₀) v := rfl

theorem harrisCompactTensorHighestFunctional_comp_unit (i₀ : Fin (hwDim e)) (p q : Fin (m + 2))
    {a : ℂ} (ha : (ℓB).comp (DB (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d
      (Matrix.single p q 1))) = a • ℓB) :
    (ℓT i₀).comp (UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d)) (unitU (m + 2) p q)) =
      a • ℓT i₀ := by
  simp only [unitU, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
  refine harrisCompactTensorHighestFunctional_comp wt hwt e c (fun i => ?_) i₀ ha
  rw [matrices_harrisMatrixPlaceLie_single]
  exact Pi.single_eq_of_ne i.2 _

/-- The ball highest functional against a matrix unit in the rotated order. -/
theorem harrisBallHighestFunctional_comp_rotated {p q : Fin (m + 2)} (hpq : p ≤ q) {Y : L}
    (hY : Y.matrices d =
      Matrix.single ((finRotate (m + 2)).symm p) ((finRotate (m + 2)).symm q) 1) :
    (ℓB).comp (DB Y) = (if p = q then harrisBallRightWeight wt p else 0) • ℓB := by
  have hw (i : Fin (m + 1)) :
      ((hwWeight (fun _ : Unit => eB) () i : ℕ) : ℂ) = ((sB - harrisBallPositiveWeight wt i.rev : ℤ) : ℂ) := by
    rw [← harrisBallWeightExponents_weight wt hwt i, Int.cast_natCast]
  cases p using Fin.cases with
  | zero =>
    rw [finRotate_symm_zero] at hY
    refine (ballHighestFunctional_comp_lie eB sB kB _ Y ?_ ?_).trans ?_
    · intro a b _
      rw [hY]
      simp [last_ne_castSucc]
    · intro i
      rw [hY]
      simp [last_ne_castSucc]
    · congr 1
      rw [hY]
      cases q using Fin.cases with
      | zero =>
        rw [finRotate_symm_zero]
        simp [last_ne_castSucc]
      | succ q =>
        rw [finRotate_symm_succ]
        simp [(Fin.succ_ne_zero q).symm, last_ne_castSucc]
  | succ p =>
    cases q using Fin.cases with
    | zero => exact absurd hpq (not_le.mpr (Fin.succ_pos p))
    | succ q =>
      have hpq' : p ≤ q := Fin.succ_le_succ_iff.mp hpq
      rw [finRotate_symm_succ, finRotate_symm_succ] at hY
      refine (ballHighestFunctional_comp_lie eB sB kB _ Y ?_ ?_).trans ?_
      · intro a b hba
        rw [hY]
        simp only [Matrix.submatrix_apply, Matrix.single_apply, Fin.castSucc_inj]
        rw [ite_eq_right]
        rintro ⟨rfl, rfl⟩
        exact absurd hpq' (not_le.mpr hba)
      · intro i
        rw [hY]
        simp
      · congr 1
        rw [hY]
        by_cases h : p = q
        · subst h
          simp [Matrix.single_apply, hw]
        · rw [ite_eq_right (fun h' => h (Fin.succ_injective _ h'))]
          simp only [Matrix.single_apply, Fin.castSucc_inj]
          simp only [Fin.castSucc_ne_last, false_and, ↓reduceIte, mul_zero, zero_add]
          exact Finset.sum_eq_zero fun x _ => by
            rw [ite_eq_right_iff.mpr fun hx => absurd (hx.1.trans hx.2.symm) h, mul_zero]

omit [Fintype I] in
theorem matrices_harrisMatrixPlaceLie_rotated (p q : Fin (m + 2)) :
    (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d (Matrix.single
      (((finRotate (m + 2)).symm.trans Fin.revPerm) p)
      (((finRotate (m + 2)).symm.trans Fin.revPerm) q) 1)).matrices d =
      Matrix.single ((finRotate (m + 2)).symm p) ((finRotate (m + 2)).symm q) 1 := by
  rw [matrices_harrisMatrixPlaceLie_single, Pi.single_eq_same]
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]

/-- The functional `ℓT i₀` against a matrix unit at the distinguished place, in the rotated and
reversed order. -/
theorem harrisCompactTensorHighestFunctional_comp_rotated (i₀ : Fin (hwDim e))
    {p q : Fin (m + 2)} (hpq : p ≤ q) :
    (ℓT i₀).comp (UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d))
      (unitU (m + 2) (((finRotate (m + 2)).symm.trans Fin.revPerm) p)
        (((finRotate (m + 2)).symm.trans Fin.revPerm) q))) =
      (if p = q then harrisBallRightWeight wt p else 0) • ℓT i₀ :=
  harrisCompactTensorHighestFunctional_comp_unit wt hwt e c i₀ _ _
    (harrisBallHighestFunctional_comp_rotated wt hwt hpq
      (matrices_harrisMatrixPlaceLie_rotated (d := d) p q))

/-- At the distinguished place, if the centre of `U(𝔤𝔩_n(ℂ))` acts on the tensor product by a
scalar, the scalar is the character of `harrisBallRightWeight wt` at the transpose. -/
theorem harrisCompactTensorLie_place_distinguished (z : VermaGL.center (m + 2)) {s : ℂ}
    (hs : UniversalEnvelopingAlgebra.lift ℂ
      ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d)) z = s • 1) :
    s = VermaShifted.character (m + 2) (harrisBallRightWeight wt)
      (VermaShifted.transposeCenter (m + 2) z) := by
  have hu (p q : Fin (m + 2)) (hpq : p < q) :
      (ℓT ⟨0, hwDim_pos e⟩).comp (UniversalEnvelopingAlgebra.lift ℂ
        ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d))
        (unitU (m + 2) (((finRotate (m + 2)).symm.trans Fin.revPerm) p)
          (((finRotate (m + 2)).symm.trans Fin.revPerm) q))) = 0 :=
    ((harrisCompactTensorHighestFunctional_comp_rotated wt hwt e c ⟨0, hwDim_pos e⟩
      hpq.le).trans (congrArg (fun a : ℂ => a • ℓT ⟨0, hwDim_pos e⟩)
        (by simp [hpq.ne] : (if p = q then harrisBallRightWeight wt p else 0) = 0))).trans
      (zero_smul ℂ _)
  have hd (p : Fin (m + 2)) :
      (ℓT ⟨0, hwDim_pos e⟩).comp (UniversalEnvelopingAlgebra.lift ℂ
        ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d))
        (unitU (m + 2) (((finRotate (m + 2)).symm.trans Fin.revPerm) p)
          (((finRotate (m + 2)).symm.trans Fin.revPerm) p))) =
        harrisBallRightWeight wt p • ℓT ⟨0, hwDim_pos e⟩ :=
    (harrisCompactTensorHighestFunctional_comp_rotated wt hwt e c ⟨0, hwDim_pos e⟩
      le_rfl).trans (congrArg (fun a : ℂ => a • ℓT ⟨0, hwDim_pos e⟩) (by simp))
  exact VermaShifted.eq_rightCharacter_of_smul_one (m + 2)
    ((finRotate (m + 2)).symm.trans Fin.revPerm) (harrisBallRightWeight wt)
    (UniversalEnvelopingAlgebra.lift ℂ ((δ).comp (KottwitzReal.harrisMatrixPlaceLie (m + 2) I d)))
    (ℓT ⟨0, hwDim_pos e⟩) (harrisCompactTensorHighestFunctional_ne_zero wt hwt e c _) hu hd z hs

end Tensor

end Langlands.Shimura
