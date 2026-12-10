import Langlands.MeasureTheory.PolarSphereRatioChart
import Langlands.Shimura.Unitary.HarrisBoundarySphereArea
import Langlands.Shimura.Unitary.UnitaryLastRowLieCoordinates

/-!
# Real coordinates for the last-row hemisphere

Separate the real part of the last complex coordinate from the coordinates
indexed by the horizontal basis of the skew-Hermitian last-row decomposition.
-/

open Matrix MeasureTheory NormedSpace
open scoped ContDiff Matrix.Norms.L2Operator

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "d" m:max => Fintype.card (UnitaryLastRowIndex m)
local notation "X" m:max => (Fin (d m) → ℝ)
local notation "E" m:max => EuclideanSpace ℂ (Fin (m + 1))
local notation "J" m:max => (Σ _ : Fin (m + 1), Fin 2)
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "V" n:max => skewCommutant (signatureAdjoint n n) (1 : Mat n)
local notation "K" n:max => skewAdjoint.submodule ℝ (Mat n)
local notation "Row" m:max => Matrix (Fin 1) (Fin m) ℂ

private def lastRowIndexToComplex (m : ℕ) : Option (UnitaryLastRowIndex m) → J m
  | none => ⟨Fin.last m, 0⟩
  | some (.inl (_, j, k)) => ⟨j.castSucc, k⟩
  | some (.inr _) => ⟨Fin.last m, 1⟩

private def lastRowComplexIndex (m : ℕ) : Option (Fin (d m)) ≃ J m :=
  (Equiv.optionCongr (Fintype.equivFin (UnitaryLastRowIndex m)).symm).trans
    (Equiv.ofBijective (lastRowIndexToComplex m) (by
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      constructor
      · rintro ⟨j, k⟩
        refine Fin.lastCases
          (motive := fun j => ∃ a, lastRowIndexToComplex m a = ⟨j, k⟩) ?_ ?_ j
        · fin_cases k
          · exact ⟨none, rfl⟩
          · exact ⟨some (.inr 0), rfl⟩
        · intro i
          exact ⟨some (.inl (0, i, k)), rfl⟩
      · simp [UnitaryLastRowIndex, Nat.add_mul]))

private def lastRowOptionCoordinates (m : ℕ) : E m ≃L[ℝ] (Option (Fin (d m)) → ℝ) :=
  (complexEuclideanRealBasis (Fin (m + 1))).repr.toContinuousLinearEquiv.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : J m => ℝ)).trans
      (LinearEquiv.piCongrLeft ℝ (fun _ : Option (Fin (d m)) => ℝ)
        (lastRowComplexIndex m).symm).toContinuousLinearEquiv)

private theorem lastRowOptionCoordinates_apply {m : ℕ} (v : E m) (a : Option (Fin (d m))) :
    lastRowOptionCoordinates m v a =
      (complexEuclideanRealBasis _).repr v (lastRowComplexIndex m a) := by
  simp [lastRowOptionCoordinates, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft',
    Equiv.piCongrLeft']

/-- Split real orthonormal coordinates into the real part of the last
coordinate and the coordinates matching the horizontal Lie algebra basis. -/
def unitaryLastRowSphereCoordinates (m : ℕ) : E m ≃L[ℝ] (ℝ × X m) :=
  (lastRowOptionCoordinates m).trans
    (LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin (d m)) => ℝ)))

theorem measurePreserving_unitaryLastRowSphereCoordinates (m : ℕ) :
    MeasurePreserving (unitaryLastRowSphereCoordinates m) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin (d m)) => ℝ)
  have he : MeasurePreserving e.symm :=
    ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have hsplit : MeasurePreserving
      (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin (d m)) => ℝ)) := by
    convert (Measure.measurePreserving_swap (μ := (volume : Measure (X m)))
      (ν := (volume : Measure ℝ))).comp he.symm using 1
    rfl
  exact hsplit.comp ((volume_measurePreserving_piCongrLeft
    (fun _ : Option (Fin (d m)) => ℝ) (lastRowComplexIndex m).symm).comp
      ((PiLp.volume_preserving_ofLp (J m)).comp
        (complexEuclideanRealBasis (Fin (m + 1))).measurePreserving_repr))

private theorem complexReal_repr {m : ℕ} (v : E m) (j : Fin (m + 1)) (k : Fin 2) :
    (complexEuclideanRealBasis _).repr v ⟨j, k⟩ = ![(v j).re, (v j).im] k := by
  change Complex.orthonormalBasisOneI.repr (v j) k = _
  rw [Complex.orthonormalBasisOneI_repr_apply]

@[simp]
theorem unitaryLastRowSphereCoordinates_fst {m : ℕ} (v : E m) :
    (unitaryLastRowSphereCoordinates m v).1 = (v (Fin.last m)).re := by
  change lastRowOptionCoordinates m v none = _
  rw [lastRowOptionCoordinates_apply]
  change (complexEuclideanRealBasis _).repr v ⟨Fin.last m, 0⟩ = _
  rw [complexReal_repr]
  rfl

private theorem unitaryLastRowSphereCoordinates_snd {m : ℕ} (v : E m)
    (a : UnitaryLastRowIndex m) :
    (unitaryLastRowSphereCoordinates m v).2 (Fintype.equivFin _ a) =
      (complexEuclideanRealBasis _).repr v (lastRowIndexToComplex m (some a)) := by
  change lastRowOptionCoordinates m v (some (Fintype.equivFin _ a)) = _
  rw [lastRowOptionCoordinates_apply]
  change (complexEuclideanRealBasis _).repr v
    (lastRowIndexToComplex m (some ((Fintype.equivFin _).symm (Fintype.equivFin _ a)))) = _
  rw [Equiv.symm_apply_apply]

/-- Take the last row of a matrix as a complex Euclidean vector. -/
def unitaryLastRowVector (m : ℕ) : Mat (m + 1) →L[ℝ] E m :=
  (show Mat (m + 1) →ₗ[ℝ] E m from
    { toFun := fun A => WithLp.toLp 2 (A (Fin.last m))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

@[simp]
theorem unitaryLastRowVector_apply {m : ℕ} (A : Mat (m + 1)) (j : Fin (m + 1)) :
    unitaryLastRowVector m A j = A (Fin.last m) j := rfl

private theorem lastRowVector_one (m : ℕ) :
    unitaryLastRowVector m 1 = WithLp.toLp 2 (Pi.single (Fin.last m) (1 : ℂ)) := by
  ext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem lastRowSphereCoordinates_one (m : ℕ) :
    unitaryLastRowSphereCoordinates m (unitaryLastRowVector m 1) = (1, 0) := by
  apply Prod.ext
  · simp
  · ext i
    obtain ⟨a, rfl⟩ := (Fintype.equivFin (UnitaryLastRowIndex m)).surjective i
    rw [unitaryLastRowSphereCoordinates_snd]
    rcases a with ⟨r, j, k⟩ | r
    · fin_cases k <;> simp [lastRowIndexToComplex, complexReal_repr,
        Ne.symm (Fin.castSucc_ne_last j)]
    · simp [lastRowIndexToComplex, complexReal_repr]

@[simp]
theorem polarSphereRatioRadius_unitaryLastRowSphereCoordinates_zero (m : ℕ) :
    polarSphereRatioRadius (unitaryLastRowSphereCoordinates m) 0 = 1 := by
  rw [polarSphereRatioRadius, ← lastRowSphereCoordinates_one m,
    ContinuousLinearEquiv.symm_apply_apply, lastRowVector_one]
  simp

private def lastRowBasisCoordinates (m : ℕ) :
    (Matrix (Fin 1) (Fin m) ℂ × ℝ) ≃ₗ[ℝ] X m :=
  (unitaryLastRowBasis m).equivFun.trans
    (LinearEquiv.piCongrLeft ℝ (fun _ : Fin (d m) => ℝ) (Fintype.equivFin _))

/-- Include the horizontal directions with zero upper-left block. -/
def unitaryLastRowHorizontal (m : ℕ) : X m →L[ℝ] V (m + 1) :=
  (unitaryLastRowLieCoordinates.toLinearMap.comp
    ((0 : X m →ₗ[ℝ] ↥(K m)).prod
      (lastRowBasisCoordinates m).symm.toLinearMap)).toContinuousLinearMap

private theorem lastRowVector_lie_castSucc {m : ℕ} (A : K m) (z : Row m) (t : ℝ)
    (j : Fin m) :
    unitaryLastRowVector m (unitaryLastRowLieCoordinates (A, z, t) : Mat (m + 1)) j.castSucc =
      z 0 j := by
  rw [unitaryLastRowVector_apply, unitaryLastRowLieCoordinates_apply]
  simp [Matrix.reindex_apply]

private theorem lastRowVector_lie_last {m : ℕ} (A : K m) (z : Row m) (t : ℝ) :
    unitaryLastRowVector m (unitaryLastRowLieCoordinates (A, z, t) : Mat (m + 1)) (Fin.last m) =
      (t : ℂ) * Complex.I := by
  rw [unitaryLastRowVector_apply, unitaryLastRowLieCoordinates_apply]
  simp [Matrix.reindex_apply]

private theorem lastRowSphereCoordinates_horizontal {m : ℕ} (x : X m) :
    unitaryLastRowSphereCoordinates m
      (unitaryLastRowVector m (unitaryLastRowHorizontal m x : Mat (m + 1))) = (0, x) := by
  let zt := (lastRowBasisCoordinates m).symm x
  change unitaryLastRowSphereCoordinates m
    (unitaryLastRowVector m (unitaryLastRowLieCoordinates (0, zt.1, zt.2) : Mat (m + 1))) = _
  apply Prod.ext
  · rw [unitaryLastRowSphereCoordinates_fst, lastRowVector_lie_last]
    simp [Complex.mul_re]
  · ext i
    obtain ⟨a, rfl⟩ := (Fintype.equivFin (UnitaryLastRowIndex m)).surjective i
    have h : (unitaryLastRowBasis m).equivFun zt a = x (Fintype.equivFin _ a) := by
      have h := congrFun ((lastRowBasisCoordinates m).apply_symm_apply x) (Fintype.equivFin _ a)
      simpa [zt, lastRowBasisCoordinates, LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft',
        Equiv.piCongrLeft, Equiv.piCongrLeft'] using h
    simp only [unitaryLastRowSphereCoordinates_snd, ← h, Module.Basis.equivFun_apply]
    rcases a with ⟨r, j, k⟩ | r
    · have hr : r = 0 := Subsingleton.elim _ _
      subst r
      rw [lastRowIndexToComplex, complexReal_repr, lastRowVector_lie_castSucc]
      simp [unitaryLastRowBasis, Module.Basis.matrix]
    · rw [lastRowIndexToComplex, complexReal_repr, lastRowVector_lie_last]
      simp [Complex.mul_im, unitaryLastRowBasis]

private def lastRowHorizontalMatrix (m : ℕ) : X m →L[ℝ] Mat (m + 1) :=
  (V (m + 1)).subtypeL.comp (unitaryLastRowHorizontal m)

private def lastRowSplitExp (m : ℕ) (x : X m) : ℝ × X m :=
  unitaryLastRowSphereCoordinates m (unitaryLastRowVector m (exp (lastRowHorizontalMatrix m x)))

private theorem lastRowSplitExp_zero (m : ℕ) : lastRowSplitExp m 0 = (1, 0) := by
  simp [lastRowSplitExp, exp_zero, lastRowSphereCoordinates_one]

private theorem contDiff_lastRowSplitExp (m : ℕ) : ContDiff ℝ 1 (lastRowSplitExp m) :=
  ((unitaryLastRowSphereCoordinates m).contDiff.comp (unitaryLastRowVector m).contDiff).comp
    ((Langlands.LinearLieGroup.contDiff_exp (Mat (m + 1))).comp
      (lastRowHorizontalMatrix m).contDiff)

private theorem hasFDerivAt_lastRowSplitExp (m : ℕ) :
    HasFDerivAt (lastRowSplitExp m) (ContinuousLinearMap.inr ℝ ℝ (X m)) 0 := by
  let A := lastRowHorizontalMatrix m
  let L := (unitaryLastRowSphereCoordinates m).toContinuousLinearMap.comp
    (unitaryLastRowVector m)
  have h : HasFDerivAt (exp : Mat (m + 1) → Mat (m + 1))
      (ContinuousLinearMap.id ℝ (Mat (m + 1))) (A 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  refine (L.hasFDerivAt.comp 0 (h.comp 0 A.hasFDerivAt)).congr_fderiv ?_
  ext1 x
  exact lastRowSphereCoordinates_horizontal x

/-- Ratio coordinates of the last row of the horizontal exponential. -/
def unitaryLastRowHorizontalRatios (m : ℕ) (x : X m) : X m :=
  polarSphereRatioCoordinates (unitaryLastRowSphereCoordinates m)
    (unitaryLastRowVector m (exp (lastRowHorizontalMatrix m x)))

theorem unitaryLastRowHorizontalRatios_apply {m : ℕ} (x : X m) :
    unitaryLastRowHorizontalRatios m x =
      polarSphereRatioCoordinates (unitaryLastRowSphereCoordinates m)
        (unitaryLastRowVector m (exp (unitaryLastRowHorizontal m x : Mat (m + 1)))) := rfl

theorem eventually_positive_unitaryLastRowHorizontalReal (m : ℕ) :
    ∀ᶠ x in nhds (0 : X m),
      0 < (unitaryLastRowSphereCoordinates m
        (unitaryLastRowVector m (exp (unitaryLastRowHorizontal m x : Mat (m + 1))))).1 := by
  have h := (contDiff_lastRowSplitExp m).continuous.continuousAt (x := 0)
  exact h.fst (lt_mem_nhds (by simp [lastRowSplitExp_zero]))

@[simp]
theorem unitaryLastRowHorizontalRatios_zero (m : ℕ) :
    unitaryLastRowHorizontalRatios m 0 = 0 := by
  change (lastRowSplitExp m 0).1⁻¹ • (lastRowSplitExp m 0).2 = _
  simp [lastRowSplitExp_zero]

theorem contDiffAt_unitaryLastRowHorizontalRatios (m : ℕ) :
    ContDiffAt ℝ 1 (unitaryLastRowHorizontalRatios m) 0 := by
  have h := (contDiff_lastRowSplitExp m).contDiffAt (x := 0)
  exact (h.fst.inv (by simp [lastRowSplitExp_zero])).smul h.snd

/-- The horizontal basis identifies the derivative of the last-row ratio
map at the identity with the identity on the real coordinates. -/
theorem hasFDerivAt_unitaryLastRowHorizontalRatios (m : ℕ) :
    HasFDerivAt (unitaryLastRowHorizontalRatios m) (ContinuousLinearMap.id ℝ (X m)) 0 := by
  have h := hasFDerivAt_lastRowSplitExp m
  have hinv := (h.fst.differentiableAt.inv (by simp [lastRowSplitExp_zero])).hasFDerivAt
  refine (hinv.smul h.snd).congr_fderiv ?_
  ext1 x
  simp [lastRowSplitExp_zero]

end

end Langlands.Shimura
