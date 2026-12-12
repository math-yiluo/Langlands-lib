import Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic
import Langlands.Representation.RealReductive.CompactLieTraceCasimir

/-! # The compact nilradical and the degree of a real block parabolic -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n → ℤ)

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- One representative of each two-element orbit of positive-grade matrix units
under reversed transpose, selected by its smaller row index. -/
abbrev BlockCompactCoordinateIndex :=
  {p : Fin n × Fin n // e p.2 < e p.1 ∧ p.1 < σ p.2}

private def compactPositiveGrade : Submodule ℂ Mat where
  carrier := {M | (∀ i j, e i ≤ e j → M i j = 0) ∧
    ∀ i j, M (σ j) (σ i) = -M i j}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨fun i j h => by simp [hX.1 i j h, hY.1 i j h], fun i j => ?_⟩
    simp only [Matrix.add_apply, hX.2 i j, hY.2 i j, neg_add]
  smul_mem' c X hX := by
    refine ⟨fun i j h => by simp [Matrix.smul_apply, hX.1 i j h], fun i j => ?_⟩
    simp only [Matrix.smul_apply, hX.2 i j, smul_neg]

private theorem mem_compactPositiveGrade (M : Mat) :
    M ∈ compactPositiveGrade σ e ↔
      M.BlockTriangular (OrderDual.toDual ∘ e) ∧ blockDiagonalPart ℂ e M = 0 ∧
      blockReversalCartan σ M = M := by
  change ((∀ i j, e i ≤ e j → M i j = 0) ∧ ∀ i j, M (σ j) (σ i) = -M i j) ↔ _
  constructor
  · intro h
    refine ⟨fun i j hlt => h.1 i j hlt.le, ?_, ?_⟩
    · ext i j
      rw [blockDiagonalPart_apply, Matrix.zero_apply]
      split_ifs with hEq
      · exact h.1 i j hEq.le
      · rfl
    · ext i j
      change -M (σ j) (σ i) = M i j
      rw [h.2 i j, neg_neg]
  · rintro ⟨hUpper, hDiag, hCartan⟩
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · rcases lt_or_eq_of_le hij with hlt | hEq
      · exact hUpper hlt
      · have h := congrArg (fun M : Mat => M i j) hDiag
        rwa [blockDiagonalPart_apply, ite_eq_left hEq, Matrix.zero_apply] at h
    · have h := congrArg (fun M : Mat => M i j) hCartan
      change -M (σ j) (σ i) = M i j at h
      exact neg_eq_iff_eq_neg.mp h

private def extendCompactPositiveGrade (hσ : Function.Involutive σ) (he : ∀ i, e (σ i) = -e i)
    (f : BlockCompactCoordinateIndex σ e → ℂ) : Mat :=
  Matrix.of fun i j =>
    if hPos : e j < e i then
      if hLt : i < σ j then f ⟨(i, j), hPos, hLt⟩
      else if hGt : σ j < i then
        -f ⟨(σ j, σ i), by rw [he i, he j]; exact neg_lt_neg hPos, by rwa [hσ i]⟩
      else 0
    else 0

private theorem extendCompactPositiveGrade_mem (hσ : Function.Involutive σ)
    (he : ∀ i, e (σ i) = -e i) (f : BlockCompactCoordinateIndex σ e → ℂ) :
    extendCompactPositiveGrade σ e hσ he f ∈ compactPositiveGrade σ e := by
  constructor
  · intro i j h
    simp [extendCompactPositiveGrade, not_lt_of_ge h]
  · intro i j
    have hPosFlip : e (σ i) < e (σ j) ↔ e j < e i := by
      rw [he i, he j, neg_lt_neg_iff]
    by_cases hPos : e j < e i
    · have hFlip := hPosFlip.mpr hPos
      rcases lt_trichotomy i (σ j) with hLt | hEq | hGt
      · have hn := not_lt_of_ge hLt.le
        simp [extendCompactPositiveGrade, hPos, hFlip, hσ i, hσ j, hLt, hn]
      · have hn₁ : ¬ i < σ j := hEq.not_lt
        have hn₂ : ¬ σ j < i := hEq.symm.not_lt
        simp [extendCompactPositiveGrade, hPos, hFlip, hσ i, hn₁, hn₂]
      · have hn := not_lt_of_ge hGt.le
        simp [extendCompactPositiveGrade, hPos, hFlip, hσ i, hGt, hn]
    · have hFlip : ¬ e (σ i) < e (σ j) := fun h => hPos (hPosFlip.mp h)
      simp [extendCompactPositiveGrade, hPos, hFlip]

private def compactPositiveGradeEquiv (hσ : Function.Involutive σ)
    (he : ∀ i, e (σ i) = -e i) :
    compactPositiveGrade σ e ≃ₗ[ℂ] (BlockCompactCoordinateIndex σ e → ℂ) where
  toFun M p := (M : Mat) p.1.1 p.1.2
  invFun f := ⟨extendCompactPositiveGrade σ e hσ he f, extendCompactPositiveGrade_mem σ e hσ he f⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    change (extendCompactPositiveGrade σ e hσ he (fun p => (M : Mat) p.1.1 p.1.2)) i j = (M : Mat) i j
    by_cases hPos : e j < e i
    · rcases lt_trichotomy i (σ j) with hLt | hEq | hGt
      · simp [extendCompactPositiveGrade, hPos, hLt]
      · have hJi : σ i = j := by rw [hEq, hσ j]
        have hAnti := M.property.2 i j
        rw [← hEq, hJi] at hAnti
        have hz : (M : Mat) i j = 0 := by
          have h : (2 : ℂ) * (M : Mat) i j = 0 := by linear_combination hAnti
          exact (mul_eq_zero.mp h).resolve_left two_ne_zero
        have hn₁ : ¬ i < σ j := hEq.not_lt
        have hn₂ : ¬ σ j < i := hEq.symm.not_lt
        simp [extendCompactPositiveGrade, hPos, hn₁, hn₂, hz]
      · simp [extendCompactPositiveGrade, hPos, not_lt_of_ge hGt.le, hGt, M.property.2 i j]
    · simp [extendCompactPositiveGrade, hPos, M.property.1 i j (le_of_not_gt hPos)]
  right_inv f := by
    funext p
    exact dite_eq_left p.2.1 |>.trans (dite_eq_left p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem complexInclusion_injective {R : RealReductiveGroup (Matrix (Fin n) (Fin n) ℝ)
    (Langlands.GeneralLinear n ℝ)} {S : Subgroup (Langlands.GeneralLinear n ℝ)}
    (D : RealReductiveSubgroup R S) : Function.Injective D.complexInclusion :=
  Module.Flat.lTensor_preserves_injective_linearMap D.lieInclusion.toLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun W : R.lieAlgebra => (W : Matrix (Fin n) (Fin n) ℝ)) h))

private theorem mem_blockReal_ambientNilradical (hσ : Function.Involutive σ)
    (Q : VoganThetaParabolic (glReal n))
    (hLie : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
    (hProj : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X))
    (X : (glReal n).complexLieAlgebra) :
    X ∈ Q.ambientNilradical ↔
      (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e) ∧
        blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X) = 0 := by
  change (∃ Y : Q.lie, Q.projection Y = 0 ∧ (Y : (glReal n).complexLieAlgebra) = X) ↔ _
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨(hLie _).mp Y.property, by rw [← hProj, hY, map_zero, map_zero]⟩
  · rintro ⟨hX, hDiag⟩
    let Y : Q.lie := ⟨X, (hLie _).mpr hX⟩
    refine ⟨Y, ?_, rfl⟩
    apply complexInclusion_injective Q.levi
    apply (glRealPairedLieMatrix σ hσ).injective
    change glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection Y)) =
      glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion 0)
    rw [hProj, map_zero, map_zero]
    exact hDiag

private theorem mem_blockReal_compactGrade (hσ : Function.Involutive σ)
    (X : (glReal n).complexLieAlgebra) :
    X ∈ (glReal n).kAlgebra ↔
      blockReversalCartan σ (glRealPairedLieMatrix σ hσ X) = glRealPairedLieMatrix σ hσ X := by
  rw [(glReal n).mem_kAlgebra_iff_complexLieCartan, ← glRealPairedLieMatrix_cartan σ hσ X]
  change ((glReal n).lieCartan.baseChange ℂ X = X) ↔ _
  exact ⟨congrArg (glRealPairedLieMatrix σ hσ), fun h => (glRealPairedLieMatrix σ hσ).injective h⟩

/-- The cohomological degree of the paired block parabolic is the number of
nonfixed reversed-transpose orbits of positive-grade matrix units. -/
def BlockRealCohomologicalDegreeStatement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) (e : Fin n → ℤ),
    (∀ i, e (σ i) = -e i) →
    ∀ Q : VoganThetaParabolic (glReal n),
      (∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e)) →
      (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
        blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X)) →
      Q.degree = Fintype.card (BlockCompactCoordinateIndex σ e)

theorem blockRealCohomologicalDegree : BlockRealCohomologicalDegreeStatement := by
  intro n σ hσ e he Q hLie hProj
  let E := glRealPairedLieMatrix σ hσ
  let D := Q.ambientNilradical ⊓ (glReal n).kAlgebra.toSubmodule
  have hD (X : (glReal n).complexLieAlgebra) :
      X ∈ D ↔ E X ∈ compactPositiveGrade σ e := by
    change (X ∈ Q.ambientNilradical ∧ X ∈ (glReal n).kAlgebra) ↔ _
    rw [mem_blockReal_ambientNilradical σ e hσ Q hLie hProj,
      mem_blockReal_compactGrade σ hσ, mem_compactPositiveGrade]
    exact and_assoc
  let f : D →ₗ[ℂ] compactPositiveGrade σ e :=
    (E.toLinearEquiv.toLinearMap.comp D.subtype).codRestrict _ (fun X => (hD X).mp X.property)
  have hf : Function.Bijective f := by
    constructor
    · intro X Y h
      exact Subtype.ext (E.injective (congrArg Subtype.val h))
    · intro M
      let X := E.symm (M : Matrix (Fin n) (Fin n) ℂ)
      have hX : E X = (M : Matrix (Fin n) (Fin n) ℂ) := E.apply_symm_apply _
      exact ⟨⟨X, (hD X).mpr (hX.symm ▸ M.property)⟩, Subtype.ext hX⟩
  let F := (LinearEquiv.ofBijective f hf).trans (compactPositiveGradeEquiv σ e hσ he)
  exact F.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℂ)

#check BlockRealCohomologicalDegreeStatement

end Langlands.RealReductive
