import Langlands.HarmonicAnalysis.JacquetActionStableTransport
import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Shahidi.LocalCoefficientCharacterChangeGeometry

/-! # Transport of Levi-normalized Jacquet truncations -/

noncomputable section

namespace Langlands.Shahidi.LeviJacquetCoordinateTransport

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory
open JacquetActionStableTransport

universe u

variable {F : Type u} [Field F]

variable [TopologicalSpace F] [IsTopologicalRing F]

local instance (r c : ℕ) :
    ContinuousSMul (upperUnipotent r F × upperUnipotent c F) (Matrix (Fin r) (Fin c) F) := by
  have ht (k : ℕ) : Continuous (fun u : upperUnipotent k F => u.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact ⟨(((ht r).comp (continuous_fst.comp continuous_fst)).matrix_mul continuous_snd).matrix_mul
    ((ht c).comp ((continuous_snd.comp continuous_fst).inv))⟩

private def diagonalUnipotentEquiv (a : Fˣ) (r : ℕ) :
    upperUnipotent (r + 1) F ≃ₜ* upperUnipotent (r + 1) F where
  toFun := characterChangeConj a r
  invFun := characterChangeConj a⁻¹ r
  left_inv g := by
    apply Subtype.ext
    simp only [characterChangeConj_val, ← characterChangeElement_inv, inv_inv]
    simp [mul_assoc]
  right_inv g := by
    apply Subtype.ext
    simp only [characterChangeConj_val, ← characterChangeElement_inv, inv_inv]
    simp [mul_assoc]
  map_mul' := (characterChangeConj a r).map_mul
  continuous_toFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun := by
    exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

private def rectangleUnipotentEquiv (a : Fˣ) (m n : ℕ) :
    (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F) ≃ₜ*
      (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F) where
  toFun t := (diagonalUnipotentEquiv a m t.1, diagonalUnipotentEquiv a n t.2)
  invFun t := ((diagonalUnipotentEquiv a m).symm t.1, (diagonalUnipotentEquiv a n).symm t.2)
  left_inv t := by simp
  right_inv t := by simp
  map_mul' g h := by simp
  continuous_toFun := ((diagonalUnipotentEquiv a m).continuous.comp continuous_fst).prodMk
    ((diagonalUnipotentEquiv a n).continuous.comp continuous_snd)
  continuous_invFun := ((diagonalUnipotentEquiv a m).symm.continuous.comp continuous_fst).prodMk
    ((diagonalUnipotentEquiv a n).symm.continuous.comp continuous_snd)

open LocalCoefficientCharacterChange

omit [TopologicalSpace F] [IsTopologicalRing F] in
private theorem raisedDiagonal_conj (a : Fˣ) (m k : ℕ) (g : GeneralLinear (m + 1) F) :
    raisedDiagonal a m k * g * (raisedDiagonal a m k)⁻¹ =
      characterChangeElement a m * g * (characterChangeElement a m)⁻¹ := by
  let C := Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) (a ^ k)
  let D := characterChangeElement a m
  change C * D * g * (C * D)⁻¹ = D * g * D⁻¹
  have hCD : C * (D * g * D⁻¹) = (D * g * D⁻¹) * C :=
    Matrix.GeneralLinearGroup.scalar_commute _ _
  calc
    C * D * g * (C * D)⁻¹ = (C * (D * g * D⁻¹)) * C⁻¹ := by simp [mul_inv_rev, mul_assoc]
    _ = _ := by rw [hCD, mul_inv_cancel_right]

variable [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableMul F]

private def upperCoordinatesAddEquiv (a : Fˣ) (m n : ℕ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) F ≃+ Matrix (Fin (m + 1)) (Fin (n + 1)) F where
  toEquiv := (upperCoordinates a m n).toEquiv
  map_add' X Y := by
    change (raisedDiagonal a m (n + 1))⁻¹⁻¹.val * (X + Y) * (characterChangeElement a n)⁻¹.val = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl

private theorem upperCoordinates_equivariant (a : Fˣ) (m n : ℕ)
    (t : upperUnipotent (m + 1) F × upperUnipotent (n + 1) F)
    (X : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upperCoordinates a m n (t • X) = rectangleUnipotentEquiv a m n t • upperCoordinates a m n X := by
  let A := raisedDiagonal a m (n + 1)
  let B := characterChangeElement a n
  have h₁ : (diagonalUnipotentEquiv a m t.1).val = A * t.1.val * A⁻¹ := by
    change (characterChangeConj a m t.1).val = _
    rw [characterChangeConj_val, raisedDiagonal_conj]
  have h₂ : (diagonalUnipotentEquiv a n t.2)⁻¹.val = B * t.2⁻¹.val * B⁻¹ := by
    rw [← map_inv]
    exact characterChangeConj_val a n t.2⁻¹
  change A⁻¹⁻¹.val * (t.1.val.val * X * t.2⁻¹.val.val) * B⁻¹.val =
    (diagonalUnipotentEquiv a m t.1).val.val * (A⁻¹⁻¹.val * X * B⁻¹.val) *
      (diagonalUnipotentEquiv a n t.2)⁻¹.val.val
  rw [h₁, h₂, inv_inv]
  simp only [Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A⁻¹.val A.val _, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc B⁻¹.val B.val (t.2⁻¹.val.val * B⁻¹.val), Units.inv_mul, Matrix.one_mul]

/-- Diagonal conjugation also conjugates the normalizing compact open subgroup.
Thus it preserves relative stabilization under the rectangular change of variables. -/
theorem hasActionStableIntegral_comp_upperCoordinates (a : Fˣ) (m n : ℕ)
    [BorelSpace (Matrix (Fin (m + 1)) (Fin (n + 1)) F)]
    {μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F)}
    {f : Matrix (Fin (m + 1)) (Fin (n + 1)) F → ℂ} {z : ℂ}
    (h : HasActionStableIntegral (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F)
      (μ.map (upperCoordinates a m n)) f z) :
    HasActionStableIntegral (upperUnipotent (m + 1) F × upperUnipotent (n + 1) F)
      μ (f ∘ upperCoordinates a m n) z := by
  apply HasActionStableIntegral.comp_equiv (upperCoordinatesAddEquiv a m n) _ _
    (rectangleUnipotentEquiv a m n) (upperCoordinates_equivariant a m n) h
  · change Continuous (fun X : Matrix (Fin (m + 1)) (Fin (n + 1)) F =>
      (raisedDiagonal a m (n + 1))⁻¹⁻¹.val * X * (characterChangeElement a n)⁻¹.val)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  · change Continuous (fun X : Matrix (Fin (m + 1)) (Fin (n + 1)) F =>
      (raisedDiagonal a m (n + 1))⁻¹.val * X * (characterChangeElement a n).val)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- Two compact open acting subgroups have a common stable truncation above
both additive thresholds. -/
theorem hasCommonAdmissibleTruncations_leviUnipotent {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}
    (T : K.TopologicalData) (r c : ℕ) :
    letI := T.topology
    HasCommonAdmissibleTruncations (upperUnipotent r K.Carrier × upperUnipotent c K.Carrier)
      (Matrix (Fin r) (Fin c) K.Carrier) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro Γ₁ Γ₂ hΓ₁ hΓ₂ K₁ K₂ hK₁ hK₂
  obtain ⟨Γ, hΓ, hsub⟩ := upperUnipotent_prod_compact_contains T r c _ (hΓ₁.union hΓ₂)
  obtain ⟨L, hL, hK₁L, hK₂L, hstable⟩ :=
    exists_common_truncation (matrix_compact_subset_compactOpen T r c) hΓ K₁ K₂ hK₁ hK₂
  exact ⟨L, hL, hK₁L, hK₂L,
    fun γ hγ => hstable γ (hsub (Set.mem_union_left _ hγ)),
    fun γ hγ => hstable γ (hsub (Set.mem_union_right _ hγ))⟩

end Langlands.Shahidi.LeviJacquetCoordinateTransport
