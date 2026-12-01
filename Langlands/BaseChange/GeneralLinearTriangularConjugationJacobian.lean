import Langlands.BaseChange.GeneralLinearRawAdjointMinorBound
import Langlands.BaseChange.GeneralLinearTriangularConjugationChart

/-! # The discriminant bound for the triangular conjugation Jacobian -/

noncomputable section

namespace Langlands.BaseChange

open Matrix
open scoped Classical

universe u

variable {F : Type u} [Field F] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "Tri" => upperTriangularSubalgebra F F n
local notation "G" => GeneralLinear n F
local notation "P" => GeneralLinear.upperTriangularSubgroup n F

variable (e : LowerMatrixEntry n ↪ Fin n × Fin n)

private def upperFactor (p : P) : Module.End F Tri :=
  LinearMap.mulLeft F ⟨p.val.val, p.property⟩

private def matrixFactor (p a : G) : Module.End F Mat :=
  (LinearMap.mulLeft F p⁻¹.val).comp (LinearMap.mulRight F a⁻¹.val)

private def scaleInputUpper (p : P) : Module.End F (TriangularConjugationIndex e → F) :=
  (triangularConjugationInput e).symm.toLinearMap ∘ₗ
    ((upperFactor p).prodMap LinearMap.id) ∘ₗ (triangularConjugationInput e).toLinearMap

private def normalizeOutput (p a : G) : Module.End F (TriangularConjugationIndex e → F) :=
  (triangularConjugationOutput e).toLinearMap ∘ₗ
    ((matrixFactor p a).prodMap LinearMap.id) ∘ₗ (triangularConjugationOutput e).symm.toLinearMap

private def normalizedDifferential (t k : G) (p : P) :
    Module.End F (TriangularConjugationIndex e → F) :=
  normalizeOutput e p.val (k⁻¹ * t * k) ∘ₗ
    triangularConjugationChartDifferential e t p.val k ∘ₗ scaleInputUpper e p

private theorem retained_entry (z : TriangularConjugationIndex e → F)
    (i : TriangularConjugationComplement e) :
    (triangularConjugationInput e z).2 i.val.1 i.val.2 = z (Sum.inr (Sum.inr i)) := by
  rw [triangularConjugationInput_snd]
  have h := (triangularConjugationColumnEquiv e).symm_apply_eq.mpr
    (triangularConjugationColumnEquiv_inr e i).symm
  exact congrArg (fun j => z (Sum.inr j)) h

private theorem normalizedDifferential_apply (t k : G) (p : P)
    (z : TriangularConjugationIndex e → F) :
    normalizedDifferential e t k p z = triangularConjugationOutput e
      ((triangularConjugationInput e z).1.val +
        adjointDefect (k⁻¹ * t * k) (k⁻¹.val * (triangularConjugationInput e z).2),
        fun i => z (Sum.inr (Sum.inr i))) := by
  let z' := scaleInputUpper e p z
  let a := k⁻¹ * t * k
  let Y := (triangularConjugationInput e z).1.val
  let X := k⁻¹.val * (triangularConjugationInput e z).2
  have hs : triangularConjugationInput e z' =
      (⟨p.val.val, p.property⟩ * (triangularConjugationInput e z).1,
        (triangularConjugationInput e z).2) := by
    simp [z', scaleInputUpper, upperFactor]
  have hY : (triangularConjugationInput e z').1.val = p.val.val * Y :=
    congrArg (fun q : Tri × Mat => q.1.val) hs
  have hX : k⁻¹.val * (triangularConjugationInput e z').2 = X := by
    rw [hs]
  have hR (i : TriangularConjugationComplement e) : z' (Sum.inr (Sum.inr i)) =
      z (Sum.inr (Sum.inr i)) := by
    rw [← retained_entry e z', ← retained_entry e z, hs]
  change normalizeOutput e p.val a (triangularConjugationChartDifferential e t p.val k z') = _
  rw [triangularConjugationChartDifferential_apply, hY, hX]
  simp only [normalizeOutput, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, hR]
  congr 1
  apply Prod.ext
  · change p.val⁻¹.val * (((p.val.val * Y) * a.val +
        p.val.val * (a.val * X - X * a.val)) * a⁻¹.val) = Y + adjointDefect a X
    have hleft (B : Mat) : p.val⁻¹.val * (p.val.val * B) = B := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hright (B : Mat) : B * a.val * a⁻¹.val = B := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_assoc p.val.val Y a.val,
      hleft (Y * a.val), hleft (a.val * X - X * a.val), Matrix.add_mul, Matrix.sub_mul,
      hright Y, hright X, adjointDefect_apply]
  · rfl

set_option maxHeartbeats 600000 in
private theorem normalizedDifferential_det (t k : G) (p : P) :
    (normalizedDifferential e t k p).det = (adjointDefectRawLowerMinor t k e).det := by
  let M := LinearMap.toMatrix' (normalizedDifferential e t k p)
  let unit (j : TriangularConjugationIndex e) : TriangularConjugationIndex e → F := Pi.single j 1
  have hentry (i j : TriangularConjugationIndex e) : M i j =
      triangularConjugationOutput e
        ((triangularConjugationInput e (unit j)).1.val +
          adjointDefect (k⁻¹ * t * k) (k⁻¹.val * (triangularConjugationInput e (unit j)).2),
          fun r => unit j (Sum.inr (Sum.inr r))) i := by
    exact (LinearMap.toMatrix'_apply _ i j).trans
      (congrFun (normalizedDifferential_apply e t k p (unit j)) i)
  have hUpper (j : UpperMatrixEntry n) :
      (triangularConjugationInput e (unit (Sum.inl j))).2 = 0 := by
    ext i r
    simp [unit]
  have hLower (j : LowerMatrixEntry n) :
      (triangularConjugationInput e (unit (Sum.inr (Sum.inl j)))).1.val = 0 := by
    ext i r
    by_cases hir : r < i <;> simp [hir, unit]
  have hUnit (j : LowerMatrixEntry n) :
      (triangularConjugationInput e (unit (Sum.inr (Sum.inl j)))).2 =
        Matrix.single (e j).1 (e j).2 1 := by
    ext i r
    rw [triangularConjugationInput_snd]
    dsimp only [unit]
    rw [Pi.single_apply, Matrix.single_apply]
    have hj : (triangularConjugationColumnEquiv e).symm (i, r) = Sum.inl j ↔
        (e j).1 = i ∧ (e j).2 = r := by
      rw [eq_comm, Equiv.eq_symm_apply, triangularConjugationColumnEquiv_inl, Prod.ext_iff]
    simp only [Sum.inr.injEq, hj]
  have h11 : M.toBlocks₁₁ = 1 := by
    ext i j
    change M (Sum.inl i) (Sum.inl j) = _
    rw [hentry, triangularConjugationOutput_upper, hUpper]
    simp [i.property, unit, Pi.single_apply, Matrix.one_apply]
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (Sum.inr i) (Sum.inl j) = 0
    cases i with
    | inl i =>
      rw [hentry, triangularConjugationOutput_lower, hUpper]
      simp [i.property]
    | inr i =>
      rw [hentry, triangularConjugationOutput_complement]
      simp [unit]
  let N := M.toBlocks₂₂
  have hN11 : N.toBlocks₁₁ = adjointDefectRawLowerMinor t k e := by
    ext i j
    change M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = _
    rw [hentry, triangularConjugationOutput_lower, hLower, hUnit, zero_add,
      adjointDefectRawLowerMinor_apply]
  have hN21 : N.toBlocks₂₁ = 0 := by
    ext i j
    change M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = 0
    rw [hentry, triangularConjugationOutput_complement]
    simp [unit]
  have hN22 : N.toBlocks₂₂ = 1 := by
    ext i j
    change M (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = _
    rw [hentry, triangularConjugationOutput_complement]
    simp [unit, Pi.single_apply, Matrix.one_apply]
  have hdetN : N.det = (adjointDefectRawLowerMinor t k e).det := by
    rw [← Matrix.fromBlocks_toBlocks N, hN11, hN21, hN22, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  have hdetM : M.det = N.det := by
    rw [← Matrix.fromBlocks_toBlocks M, h11, h21, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
  simpa [M] using hdetM.trans hdetN

set_option maxHeartbeats 600000 in
private theorem minor_det_eq (t k : G) (p : P) :
    (adjointDefectRawLowerMinor t k e).det =
      (matrixFactor p.val (k⁻¹ * t * k)).det *
        ((triangularConjugationChartDifferential e t p.val k).det * (upperFactor p).det) := by
  have hin : (scaleInputUpper e p).det = ((upperFactor p).prodMap
      (LinearMap.id : Module.End F Mat)).det :=
    LinearMap.det_conj ((upperFactor p).prodMap (LinearMap.id : Module.End F Mat))
      (triangularConjugationInput e).symm
  have hout : (normalizeOutput e p.val (k⁻¹ * t * k)).det =
      ((matrixFactor p.val (k⁻¹ * t * k)).prodMap
        (LinearMap.id : Module.End F (TriangularConjugationComplement e → F))).det :=
    LinearMap.det_conj
      ((matrixFactor p.val (k⁻¹ * t * k)).prodMap
        (LinearMap.id : Module.End F (TriangularConjugationComplement e → F)))
      (triangularConjugationOutput e)
  rw [← normalizedDifferential_det e t k p, normalizedDifferential, LinearMap.det_comp,
    LinearMap.det_comp, hin, hout]
  simp only [LinearMap.det_prodMap, LinearMap.det_id, mul_one]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem continuous_upperFactor_det : Continuous (fun p : P => (upperFactor p).det) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let E := upperMatrixEntryLinearEquiv F n
  let f (p : P) := E.toLinearMap ∘ₗ upperFactor p ∘ₗ E.symm.toLinearMap
  have heq (p : P) : (upperFactor p).det = (LinearMap.toMatrix' (f p)).det := by
    rw [LinearMap.det_toMatrix']
    exact (LinearMap.det_conj (upperFactor p) E).symm
  simp_rw [heq]
  apply Continuous.matrix_det (continuous_matrix fun i j => ?_)
  rw [show (fun p : P => LinearMap.toMatrix' (f p) i j) =
    (fun p : P => (p.val.val * (E.symm (Pi.single j 1)).val) i.val.1 i.val.2) by
      funext p
      rw [LinearMap.toMatrix'_apply]
      rfl]
  exact ((Units.continuous_val.comp continuous_subtype_val).mul_const _).matrix_elem _ _

private theorem continuous_matrixFactor_det :
    Continuous (fun q : G × G => (matrixFactor q.1 q.2).det) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let b := Matrix.stdBasis F (Fin n) (Fin n)
  have hrepr (X : Mat) (i : Fin n × Fin n) : b.repr X i = X i.1 i.2 := by
    obtain ⟨i, j⟩ := i
    simp [b, Matrix.stdBasis, Pi.basis_repr]
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.toMatrix_apply, hrepr, matrixFactor, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  exact ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).mul
    (continuous_const.mul (Units.continuous_val.comp (continuous_inv.comp continuous_snd)))).matrix_elem _ _

/-- On compact parameter, triangular factor and conjugator sets, some square chart
has Jacobian determinant at least a fixed positive multiple of the square root of the
absolute discriminant. -/
def GeneralLinearTriangularConjugationJacobianStatement.{v} : Prop :=
  ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (T : WeylTorus F n)
    (S : Set T.val) (U : Set (GeneralLinear.upperTriangularSubgroup n F))
    (K : Set (GeneralLinear n F)), IsCompact S → IsCompact U → IsCompact K →
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ p ∈ U, ∀ k ∈ K,
      ∃ e : LowerMatrixEntry n ↪ Fin n × Fin n,
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant t.val)) ≤
          C * LocalField.residueNormalizedAbsoluteValue F
            (triangularConjugationChartDifferential e t.val p.val k).det

theorem generalLinearTriangularConjugationJacobian :
    GeneralLinearTriangularConjugationJacobianStatement.{u} := by
  intro F _ _ _ _ n T S U K hS hU hK
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨C, hC, hminor⟩ := generalLinearRawAdjointMinorBound F n T S K hS hK
  let conj (q : T.val × GeneralLinear n F) := q.2⁻¹ * q.1.val * q.2
  let A := conj '' (S ×ˢ K)
  have hA : IsCompact A := (hS.prod hK).image
    (((continuous_inv.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)).mul
      continuous_snd)
  let factors (q : GeneralLinear.upperTriangularSubgroup n F × GeneralLinear n F) :=
    LocalField.residueNormalizedAbsoluteValue F (matrixFactor q.1.val q.2).det *
      LocalField.residueNormalizedAbsoluteValue F (upperFactor q.1).det
  have hcont : Continuous factors := by
    let hAbs := Plancherel.continuous_residueNormalizedAbsoluteValue F
    exact (hAbs.comp (continuous_matrixFactor_det.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).mul
      (hAbs.comp (continuous_upperFactor_det.comp continuous_fst))
  obtain ⟨B, hB⟩ := (hU.prod hA).bddAbove_image hcont.continuousOn
  refine ⟨C * max 1 B, mul_pos hC (zero_lt_one.trans_le (le_max_left _ _)),
    fun t ht p hp k hk => ?_⟩
  obtain ⟨e, he⟩ := hminor t ht k hk
  refine ⟨e, he.trans ?_⟩
  have hb : factors (p, conj (t, k)) ≤ max 1 B :=
    (hB (Set.mem_image_of_mem factors
      (Set.mk_mem_prod hp (Set.mem_image_of_mem conj (Set.mk_mem_prod ht hk))))).trans
      (le_max_right _ _)
  rw [minor_det_eq, map_mul, map_mul]
  let av := LocalField.residueNormalizedAbsoluteValue F
  calc
    _ = C * (factors (p, conj (t, k)) * av
          (triangularConjugationChartDifferential e t.val p.val k).det) := by
        dsimp [factors, conj]
        ring
    _ ≤ _ := by
      rw [mul_assoc C (max 1 B)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb (AbsoluteValue.nonneg _ _)) hC.le

end Langlands.BaseChange
