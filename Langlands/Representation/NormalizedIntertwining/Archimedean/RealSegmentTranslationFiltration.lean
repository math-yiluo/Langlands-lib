import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationCompactLine

/-!
# The block-height filtration of the real translation coefficient

The sum of diagonal weights against the block grades defines a
filtration of the finite exterior tensor. The compact Levi and
parabolic preserve it, and the nilradical increases height.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open JacquetTranslation

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private translationDiagonal_coordinate lie_diagonal_matrixSingle
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine
open private blockRealUpperLie blockReal_mem_normalizer
  from Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (e : Fin n → ℤ)

local notation "I" => TranslationTensorIndex n p m
local notation "V" => (TranslationTensorIndex n p m → ℂ)
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "M" => realTranslationTensorPair n p m σ hσ
local notation "ρ" => ModuleRep.lieAction (realTranslationTensorPair n p m σ hσ)
local notation "z" => (fun i : Fin n => (e i : ℂ))
local notation "D" => translationDiagonalLie σ hσ (fun i : Fin n => (e i : ℂ))

/-- Height of a coordinate weight against the ordered block grading. -/
def realSegmentTranslationHeight (v : I) : ℝ :=
  (translationWeightForm v z).re

/-- Coordinates supported on weights at least the indicated height. -/
def realSegmentTranslationHeightAtLeast (r : ℝ) : Submodule ℂ V where
  carrier := {x | ∀ v, realSegmentTranslationHeight e v < r → x v = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy v hv := by simp only [Pi.add_apply, hx v hv, hy v hv, add_zero]
  smul_mem' t x hx v hv := by simp only [Pi.smul_apply, hx v hv, smul_zero]

theorem realSegmentTranslationHeightAtLeast_antitone :
    Antitone (realSegmentTranslationHeightAtLeast (p := p) (m := m) e) :=
  fun _ _ h _ hx v hv => hx v (hv.trans_le h)

private theorem heightShift_of_commutator (A : V →ₗ[ℂ] V) (a : ℂ)
    (hA : ∀ x : V, ρ D (A x) = A (ρ D x) + a • A x)
    {r : ℝ} {x : V} (hx : x ∈ realSegmentTranslationHeightAtLeast e r) :
    A x ∈ realSegmentTranslationHeightAtLeast e (r + a.re) := by
  classical
  let b := Pi.basisFun ℂ I
  have hb (u : I) : b u = translationCoordinates n p m (translationTensorBasis n p m u) := by
    ext v
    simp [b, translationCoordinates, Pi.single_apply, eq_comm]
  have hxSplit : (∑ u, x u • b u) = x := by
    ext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single v]
    · simp [b]
    · intro u hv
      simp [b, Ne.symm hv]
  intro v hv
  rw [← hxSplit, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : x u = 0
  · rw [hu, zero_mul]
  · have hGrade : r ≤ realSegmentTranslationHeight e u := le_of_not_gt fun h => hu (hx u h)
    suffices h : (A (b u)) v = 0 by rw [h, mul_zero]
    by_contra hn
    have hDiag : ρ D (b u) = translationWeightForm u z • b u := by
      rw [hb]
      exact realSegmentTranslationDiagonal n p m σ hσ z u
    have h := congrFun (hA (b u)) v
    rw [hDiag, map_smul] at h
    change ρ D (A (b u)) v =
      translationWeightForm u z * (A (b u)) v + a * (A (b u)) v at h
    rw [translationDiagonal_coordinate σ hσ, ← add_mul] at h
    have h' := congrArg Complex.re (mul_right_cancel₀ hn h)
    change realSegmentTranslationHeight e v = realSegmentTranslationHeight e u + a.re at h'
    linarith

private theorem matrixUnit_heightShift (i j : Fin n) {r : ℝ} {x : V}
    (hx : x ∈ realSegmentTranslationHeightAtLeast e r) :
    ρ ((E).symm (Matrix.single i j (1 : ℂ))) x ∈
      realSegmentTranslationHeightAtLeast e (r + ((e i : ℝ) - (e j : ℝ))) := by
  let Y := (E).symm (Matrix.single i j (1 : ℂ))
  have hLie : ⁅D, Y⁆ = (z i - z j) • Y := by
    change ⁅(E).symm (Matrix.diagonal z), Y⁆ = _
    rw [← LieEquiv.map_lie, lie_diagonal_matrixSingle, map_smul]
  have h := heightShift_of_commutator σ hσ e (ρ Y) (z i - z j) ?_ hx
  · simpa only [Complex.sub_re, Complex.intCast_re] using h
  · intro y
    have hh := LinearMap.congr_fun ((ρ).map_lie D Y) y
    rw [hLie, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply] at hh
    exact (sub_eq_iff_eq_add.mp hh.symm).trans (add_comm _ _)

private theorem parabolic_heightShift (X : (glReal n).complexLieAlgebra)
    {r d : ℝ} {x : V} (hx : x ∈ realSegmentTranslationHeightAtLeast e r)
    (hEntries : ∀ i j, (E X) i j ≠ 0 → d ≤ (e i : ℝ) - (e j : ℝ)) :
    ρ X x ∈ realSegmentTranslationHeightAtLeast e (r + d) := by
  let A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] V :=
    (LinearMap.applyₗ (R := ℂ) x).comp ((ρ).toLinearMap.comp (E).symm.toLinearEquiv.toLinearMap)
  have hX : ρ X x = A (E X) := by
    change ρ X x = ρ ((E).symm (E X)) x
    rw [LieEquiv.symm_apply_apply]
  have hSum : A (E X) = ∑ i, ∑ j, A (Matrix.single i j (E X i j)) := by
    simp only [← map_sum]
    exact congrArg A (Matrix.sum_sum_single (E X)).symm
  rw [hX, hSum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  by_cases h : E X i j = 0
  · simp [h]
  · rw [show Matrix.single i j (E X i j) = (E X i j) • Matrix.single i j (1 : ℂ) by
      simp [Matrix.smul_single, smul_eq_mul], map_smul]
    apply Submodule.smul_mem
    refine realSegmentTranslationHeightAtLeast_antitone e (add_le_add_right (hEntries i j h) r) ?_
    exact matrixUnit_heightShift σ hσ e i j hx

variable (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))

include he hQ in
private theorem compact_fixes_height_direction (k : Q.levi.group.maximalCompact) :
    (glReal n).pairAdjoint (Q.levi.compactInclusion k) D = D := by
  have hLie : Q.lie = blockRealUpperLie σ hσ e := LieSubalgebra.ext _ _ fun X => hQ X
  let a := Q.levi.compactInclusion k
  have ha : (a : Langlands.GeneralLinear n ℝ) ∈ (glReal n).complexLieNormalizer
      (blockRealUpperLie σ hσ e) := by rw [← hLie]; exact k.1.2
  let g := glRealPairedMatrixUnit σ hσ (a : Langlands.GeneralLinear n ℝ)
  have hg : g ∈ blockLeviSubgroup ℂ e := (blockReal_mem_normalizer σ hσ e he _).mp ha
  have hCom : (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal z =
      Matrix.diagonal z * (g : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : e i = e j
    · simp only [h, mul_comm]
    · rw [(mem_blockLeviSubgroup ℂ e).mp hg i j h, zero_mul, mul_zero]
  have hD : E D = Matrix.diagonal z := LieEquiv.apply_symm_apply _ _
  apply (E).injective
  change E ((glReal n).pairAdjoint a D) = E D
  rw [VoganThetaParabolic.pairAdjoint_eq_complexAdjoint, glRealPairedLieMatrix_adjoint, hD]
  change (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal z *
    (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal z
  rw [hCom, mul_assoc]
  change Matrix.diagonal z * (↑(g * g⁻¹) : Matrix (Fin n) (Fin n) ℂ) = _
  rw [mul_inv_cancel, Units.val_one, mul_one]

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)

/-- The parabolic preserves the translation height filtration, and vectors
in the kernel of the block diagonal Levi projection raise it by one. -/
def RealSegmentTranslationFiltrationStatement : Prop :=
  (∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) = blockDiagonalPart ℂ e (E X.val)) →
  ∀ r : ℝ,
    PlaceComponent.IsStable (F).groupAction (F).lieAction (realSegmentTranslationHeightAtLeast e r) ∧
    ∀ (X : Q.lie), Q.projection X = 0 →
      ∀ x ∈ realSegmentTranslationHeightAtLeast e r,
        (F).lieAction X x ∈ realSegmentTranslationHeightAtLeast e (r + 1)

include he hQ in
theorem realSegmentTranslationFiltration :
    RealSegmentTranslationFiltrationStatement (p := p) (m := m) σ hσ e Q := by
  intro hProjection r
  have hAllowed (X : Q.lie) (i j : Fin n) (h : E X.val i j ≠ 0) : e j ≤ e i :=
    le_of_not_gt fun hl => h (((hQ X.val).mp X.prop) (show
      OrderDual.toDual (e j) < OrderDual.toDual (e i) from hl))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k x hx
    let a := Q.levi.compactInclusion k
    let B := (M).groupAction a
    have hg (y : V) : ρ D (B y) = B (ρ D y) + (0 : ℂ) • B y := by
      have h := (M).isGKModule.2.2.2 a D y
      change B (ρ D y) = ρ ((glReal n).pairAdjoint (Q.levi.compactInclusion k) D) (B y) at h
      rw [compact_fixes_height_direction σ hσ e he Q hQ k] at h
      simpa only [zero_smul, add_zero] using h.symm
    have h := heightShift_of_commutator σ hσ e B 0 hg hx
    change B x ∈ realSegmentTranslationHeightAtLeast e r
    simpa only [Complex.zero_re, add_zero] using h
  · intro X x hx
    have h := parabolic_heightShift σ hσ e X.val (d := 0) hx
      (fun i j h => sub_nonneg.mpr (by exact_mod_cast hAllowed X i j h))
    change ρ X.val x ∈ realSegmentTranslationHeightAtLeast e r
    simpa only [add_zero] using h
  · intro X hNil x hx
    apply parabolic_heightShift σ hσ e X.val hx
    intro i j h
    have hne : e j ≠ e i := by
      intro heq
      apply h
      have hd := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) (hProjection X)
      rw [hNil, map_zero, map_zero, Matrix.zero_apply, blockDiagonalPart_apply,
        ite_eq_left heq.symm] at hd
      exact hd.symm
    have hlt : e j < e i := lt_of_le_of_ne (hAllowed X i j h) hne
    have h1 : (1 : ℤ) ≤ e i - e j := by omega
    exact_mod_cast h1

#check RealSegmentTranslationFiltrationStatement

end Langlands.NormalizedIntertwining.Archimedean
