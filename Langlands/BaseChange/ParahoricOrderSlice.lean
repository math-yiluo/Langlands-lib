import Langlands.BaseChange.CyclicInductionLieParahoricShift
import Langlands.BaseChange.CyclicInductionRegularDensity
import Langlands.BaseChange.LieParahoricSliceTraceVanishing
import Langlands.BaseChange.RotationCosetTables

/-! # Determinant slices of parahoric orders -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet CyclicInductionLieParahoricShift
open GeneralLinear HarmonicAnalysis Hecke MeasureTheory QuotientIntegration RotationCosetTables
open TraceFormula ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem isClopen_inOrd {n : ℕ} (B : BlockShape n) :
    IsClopen {x : Matrix (Fin n) (Fin n) F | InOrd (blkOf B) x} := by
  let C (i j : Fin n) : Set F :=
    if blkOf B j < blkOf B i then {x | valuation F x < 1} else {x | valuation F x ≤ 1}
  have hC (i j : Fin n) : IsClopen (C i j) := by
    by_cases h : blkOf B j < blkOf B i
    · simpa only [C, ite_eq_left h, Valuation.restrict_lt_one_iff] using
        (valuation F).isClopen_ball (r := 1)
    · simpa only [C, ite_eq_right h, Valuation.restrict_le_one_iff] using
        (valuation F).isClopen_closedBall (r := 1) one_ne_zero
  have heq : {x : Matrix (Fin n) (Fin n) F | InOrd (blkOf B) x} =
      ⋂ i, ⋂ j, (fun x : Matrix (Fin n) (Fin n) F => x i j) ⁻¹' C i j := by
    ext x
    simp only [Set.mem_ofPred, InOrd, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    by_cases h : blkOf B j < blkOf B i
    · simp [C, h, and_iff_right_of_imp le_of_lt]
    · simp [C, h]
  rw [heq]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (hC i j).preimage (continuous_apply_apply i j)

private def matrixSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {x | InOrd (blkOf B) x ∧ valuation F x.det = valuation F (a : F)}

private theorem isClopen_matrixSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    IsClopen (matrixSlice B a) := by
  have ha : (valuation F).restrict (a : F) ≠ 0 := by
    simp [a.ne_zero]
  have hs : IsClopen {x : F | valuation F x = valuation F (a : F)} := by
    simpa only [Valuation.restrict_inj] using (valuation F).isClopen_sphere ha
  exact (isClopen_inOrd B).inter (hs.preimage continuous_id.matrix_det)

private theorem isCompact_matrixSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    IsCompact (matrixSlice B a) := by
  have hB := isCompact_univ_pi (ι := Fin n) fun _ =>
    isCompact_univ_pi (ι := Fin n) fun _ => IsNonarchimedeanLocalField.isCompact_closedBall F 1
  exact hB.of_isClosed_subset (isClopen_matrixSlice B a).isClosed fun x hx =>
    Set.mem_pi.mpr fun i _ => Set.mem_pi.mpr fun j _ => (hx.1 i j).1

/-- Invertible elements of the parahoric order with determinant of the prescribed valuation. -/
def parahoricOrderSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) : Set (GeneralLinear n F) :=
  Units.val ⁻¹' matrixSlice B a

theorem isClopen_parahoricOrderSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    IsClopen (parahoricOrderSlice B a) :=
  (isClopen_matrixSlice B a).preimage Units.continuous_val

theorem isCompact_parahoricOrderSlice {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    IsCompact (parahoricOrderSlice B a) := by
  apply (isEmbedding_generalLinear_val (E := F) n).isInducing.isCompact_preimage'
    (isCompact_matrixSlice B a)
  intro x hx
  have hdet : x.det ≠ 0 := by
    intro h
    exact ((valuation F).ne_zero_iff.mpr a.ne_zero) (hx.2.symm.trans (h ▸ map_zero _))
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero x hdet, rfl⟩

/-- The determinant slice indicator with the index normalization of the rotation test. -/
def parahoricOrderSliceTest {n : ℕ} (B : BlockShape n) (a : Fˣ) :
    SchwartzBruhat (GeneralLinear n F) :=
  ((J0 F (blkOf B)).relIndex (standardMaximalCompact F n) : ℂ) •
    TestFunction.characteristic (isClopen_parahoricOrderSlice B a) (isCompact_parahoricOrderSlice B a)

open Classical in
theorem parahoricOrderSliceTest_apply {n : ℕ} (B : BlockShape n) (a : Fˣ)
    (x : GeneralLinear n F) :
    parahoricOrderSliceTest B a x =
      if InOrd (blkOf B) x.val ∧ valuation F x.val.det = valuation F (a : F) then
        ((J0 F (blkOf B)).relIndex (standardMaximalCompact F n) : ℂ) else 0 := by
  change ((J0 F (blkOf B)).relIndex (standardMaximalCompact F n) : ℂ) *
    (parahoricOrderSlice B a).indicator (fun _ => 1) x = _
  by_cases hx : InOrd (blkOf B) x.val ∧ valuation F x.val.det = valuation F (a : F)
  · have hmem : x ∈ parahoricOrderSlice B a := hx
    simp only [Set.indicator_of_mem hmem, ite_eq_left hx, mul_one]
  · have hmem : x ∉ parahoricOrderSlice B a := hx
    simp only [Set.indicator_of_notMem hmem, ite_eq_right hx, mul_zero]

theorem parahoricOrderSliceTest_mem_biInvariant {m : ℕ} (B : BlockShape (m + 1)) (a : Fˣ) :
    parahoricOrderSliceTest B a ∈ TestFunction.biInvariant (J0 F (blkOf B)) (J0 F (blkOf B)) := by
  classical
  refine ⟨fun k x => ?_, fun k x => ?_⟩
  · rw [parahoricOrderSliceTest_apply, parahoricOrderSliceTest_apply]
    exact if_congr (LieParahoricSliceTraceVanishing.slice_mul_iff (blkOf B) k.property x _) rfl rfl
  · have hdet : valuation F ((x * k.val : GeneralLinear (m + 1) F).val.det) =
        valuation F x.val.det := by
      rw [Units.val_mul, Matrix.det_mul, map_mul,
        LieParahoricSliceTraceVanishing.valuation_det_of_mem_Kint (J0_le_Kint _ k.property), mul_one]
    have hord : InOrd (blkOf B) ((x * k.val : GeneralLinear (m + 1) F).val) ↔
        InOrd (blkOf B) x.val := by
      rw [Units.val_mul]
      refine ⟨fun h => ?_, fun h => h.mul k.property.1⟩
      have h' := h.mul k.property.2
      rwa [mul_assoc, Units.mul_inv, mul_one] at h'
    simp only [parahoricOrderSliceTest_apply, hdet, hord]

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Translation by `η (1 + ·)` identifies the weighted orbital value of the
zero rotation test with that of the determinant slice of the order. -/
def ParahoricOrderSliceOrbitalShiftStatement : Prop :=
  ∀ {n : ℕ} {π : 𝒪[F]} (hπ : Irreducible π) (η : F), valuation F (η - 1) < 1 →
    ∀ (γ z : GeneralLinear n F),
      γ.val = η • (1 + z.val) → valuation F γ.val.det = 1 →
      ∃ h : glCentralizer γ = glCentralizer z,
        ∀ (κ : Fˣ →* Circle) (ν : Measure (LeftQuotient (glCentralizer γ))) (B : BlockShape n),
          kappaOrbitalIntegral κ z (ν.map (leftQuotientEquivOfEq h))
            (parahoricOrderSliceTest B (determinant z)) =
          kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ B 0)

theorem parahoricOrderSliceOrbitalShift : ParahoricOrderSliceOrbitalShiftStatement (F := F) := by
  classical
  intro n π hπ η hη γ z hγ hdet
  have h : glCentralizer γ = glCentralizer z :=
    twistedCentralizer_eq_of_eq_smul (ne_zero_of_val_sub_one_lt_one hη) hγ
  refine ⟨h, fun κ ν B => ?_⟩
  by_cases hκ : ∀ x ∈ glCentralizer γ, (κ.comp determinant) x = 1
  · have hz : ∀ x ∈ glCentralizer z, (κ.comp determinant) x = 1 := h ▸ hκ
    rw [kappaOrbitalIntegral, dite_eq_left hz, kappaOrbitalIntegral, dite_eq_left hκ]
    let c : ℂ := (J0 F (blkOf B)).relIndex (standardMaximalCompact F n)
    have hs : ⇑(parahoricOrderSliceTest B (determinant z)) = fun x =>
        c * if valuation F x.val.det = valuation F z.val.det ∧ InOrd (blkOf B) x.val then 1 else 0 := by
      funext x
      rw [parahoricOrderSliceTest_apply]
      calc
        _ = (if valuation F x.val.det = valuation F z.val.det ∧ InOrd (blkOf B) x.val
          then c else 0) := if_congr and_comm rfl rfl
        _ = _ := by split <;> simp
    have hr : ⇑(rotationCosetTest hπ B 0) = fun x => c * if x ∈ J0 F (blkOf B) then 1 else 0 := by
      funext x
      rw [rotationCosetTest_apply, zpow_zero, inv_one, one_mul]
      split <;> simp [c]
    rw [hs, hr]
    exact weightedOrbitalIntegral_parahoric_eq (blkOf B) hη hγ hdet (κ.comp determinant) hκ hz ν c
  · have hz : ¬ ∀ x ∈ glCentralizer z, (κ.comp determinant) x = 1 := h ▸ hκ
    rw [kappaOrbitalIntegral, dite_eq_right hz, kappaOrbitalIntegral, dite_eq_right hκ]

end Langlands.BaseChange
