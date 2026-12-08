import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisNonEllipticCompactness
import Langlands.Shimura.PEL.HarrisNonEllipticWittForm
import Langlands.Shimura.Unitary.DiagonalWeightConjugacy
import Langlands.Shimura.Unitary.HarrisBallBoostAdjoint

/-! # Witt Levi representatives of the regular non-elliptic classes -/

noncomputable section

open NumberField Matrix
open Langlands.Algebra.RankOneMatrix
open Langlands.Shimura.ComplexMatrix (weightPermutationUnit weightPermutationUnit_conj_diagonal)
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "Mat" => Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "hab" => harrisWitt_indices_ne r
local notation "coord" => pointMatrices D C
local notation "place" => C.distinguished
local notation "witt" => wittConjugation hab
local notation "W" => harrisRealWittEvaluation D C

private theorem splitDiagonal_comp_perm (l m : Fin (r + 2)) (hml : m ≠ l) :
    ∃ q : Equiv.Perm (Fin (r + 2)), splitDiagonal l m 2 ∘ q = splitDiagonal a b 2 := by
  let e := Equiv.swap a l
  have hea : e a = l := Equiv.swap_apply_left _ _
  have hel : e b ≠ l := fun h => hab (e.injective (hea.trans h.symm))
  let q := e.trans (Equiv.swap (e b) m)
  have hqa : q a = l := by
    change Equiv.swap (e b) m (e a) = l
    rw [hea, Equiv.swap_apply_of_ne_of_ne hel.symm hml.symm]
  have hqb : q b = m := Equiv.swap_apply_left _ _
  refine ⟨q, ?_⟩
  funext i
  change splitDiagonal l m 2 (q i) = splitDiagonal a b 2 i
  by_cases hi : i = a
  · subst i
    rw [hqa, splitDiagonal_left, splitDiagonal_left]
  by_cases hj : i = b
  · subst i
    rw [hqb, splitDiagonal_right hml, splitDiagonal_right (Ne.symm hab)]
  exact (splitDiagonal_other (fun h => hi (q.injective (h.trans hqa.symm)))
    (fun h => hj (q.injective (h.trans hqb.symm))) _).trans
      (splitDiagonal_other hi hj _).symm

private def wittBasisUnit : Matˣ :=
  Units.map Matrix.toLinAlgEquiv'.symm.toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (wittBasis hab))

local notation "Q" => wittBasisUnit (r := r)

private theorem wittConjugation_eq_units (X : Mat) :
    witt X = (Q : Mat) * X * (↑(Q⁻¹ : Matˣ) : Mat) := by
  change Matrix.toLinAlgEquiv'.symm ((wittBasis hab).conjAlgEquiv ℂ
    (Matrix.toLinAlgEquiv' X)) = _
  apply Matrix.toLinAlgEquiv'.injective
  rw [AlgEquiv.apply_symm_apply, map_mul, map_mul]
  change (wittBasis hab).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' X) =
    Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (wittBasis hab).toLinearMap) *
      Matrix.toLinAlgEquiv' X *
      Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (wittBasis hab).symm.toLinearMap)
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rfl

private theorem wittDiagonal_log_two :
    harrisBallWittDiagonal r (Real.log 2) = diagonal (splitDiagonal a b 2) := by
  unfold harrisBallWittDiagonal
  apply congrArg diagonal
  funext i
  have hlog : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  by_cases hi : i = a
  · subst i
    rw [weight_left, splitDiagonal_left]
    norm_num [hlog]
  by_cases hj : i = b
  · subst i
    rw [weight_right hab, splitDiagonal_right (Ne.symm hab)]
    norm_num [hlog, Real.exp_neg]
  rw [splitDiagonal_other hi hj]
  simp [weight, hi, hj]

private theorem splitDiagonal_separates_weights (i j : Fin (r + 2))
    (h : splitDiagonal a b (2 : ℂ) i = splitDiagonal a b 2 j) :
    weight a b i = weight a b j := by
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    by_cases hi' : i = b <;> by_cases hj' : j = b <;>
    norm_num [splitDiagonal, hi, hj, hi', hj'] at h <;> simp [weight, hi, hj, hi', hj']

private theorem exists_splitElement_witt_conjugacy {γ : G} (F₀ : NonEllipticFrame D C γ) :
    ∃ k : G₁, W ((k.val * F₀.splitElement.val * k.val⁻¹).val.1 : B) =
      diagonal (splitDiagonal a b 2) := by
  let s := F₀.splitElement
  let boost := harrisBallBoost Unit () r (Real.log 2)
  let X := coord s.val place
  let Y := harrisUnitaryMatrix boost ()
  let U := F₀.basis place
  let d := splitDiagonal F₀.leftIndex F₀.rightIndex (2 : ℂ)
  have hX : X = (U : Mat) * diagonal d * (↑(U⁻¹ : Matˣ) : Mat) := by
    change coord F₀.splitElement.val place = _
    rw [NonEllipticFrame.splitElement, F₀.pointMatrices_splitPoint,
      F₀.splitEigenvalue_distinguished]
    rfl
  have hY : (witt).symm Y = diagonal (splitDiagonal a b 2) :=
    (harrisBallBoost_matrix_witt (r := r) (I := Unit) (d := ()) _).trans wittDiagonal_log_two
  obtain ⟨q, hq⟩ := splitDiagonal_comp_perm F₀.leftIndex F₀.rightIndex F₀.indices_ne
  let V := weightPermutationUnit ℂ q
  have hV : (V : Mat) * diagonal d * (↑(V⁻¹ : Matˣ) : Mat) =
      diagonal (splitDiagonal a b 2) := by
    exact (weightPermutationUnit_conj_diagonal ℂ q d).trans (congrArg diagonal hq)
  let u := Q * V * U⁻¹
  have hu : SemiconjBy (u : Mat) X Y := by
    change (u : Mat) * X = Y * (u : Mat)
    rw [hX, ← (witt).apply_symm_apply Y, hY, wittConjugation_eq_units, ← hV]
    simp only [u, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
  have hs : multiplier σ s.val = 1 := rfl
  have hXform : Xᴴ * signatureMatrix (r + 2) (r + 2 - 1) * X =
      (1 : ℂ) • signatureMatrix (r + 2) (r + 2 - 1) := by
    simpa [X, hs] using conjTranspose_pointMatrices_similitude D C s.val place
  have hYunit : Y * signatureAdjoint (r + 2) (r + 2 - 1) Y = algebraMap ℝ Mat 1 := by
    let inv := harrisArchimedeanInvolution (r + 2) Unit ()
    have h := congrFun ((inv.mem_unitary_iff boost.val).mp boost.property) ()
    simpa only [Y, inv, Pi.mul_apply, Pi.one_apply, harrisArchimedeanInvolution_apply_apply,
      harrisSignature, ite_true, map_one, signatureAdjoint_eq, Matrix.star_eq_conjTranspose] using h
  have hYform := conjTranspose_mul_signature_mul_of_similitude hYunit (one_ne_zero : (1 : ℝ) ≠ 0)
  have heigen : X * (U : Mat) = (U : Mat) * diagonal d := by
    rw [hX, mul_assoc, Units.inv_mul, mul_one]
  have hroot : (2 : ℂ) ∈ X.charpoly.roots := by
    rw [charpoly_roots_eq_of_mul_eq_diagonal X U d heigen, Multiset.mem_map]
    exact ⟨F₀.leftIndex, by simp, splitDiagonal_left _⟩
  obtain ⟨k, hk⟩ := exists_signatureUnitary_semiconj (r := r + 2 - 1) (c := (1 : ℝ))
    (by omega) one_ne_zero (by simpa using hXform) hYform
    (F₀.isSemisimple_splitElement place) u hu
    (Or.inr ⟨2, hroot, by norm_num [Complex.normSq_apply]⟩)
  let k₀ : signatureUnitary (r + 2) (if place = place then r + 2 - 1 else r + 2) :=
    ⟨k.val, by rw [ite_eq_left rfl]; exact k.property⟩
  let v : PlacewiseUnitary D C := Function.update (fun _ => 1) place k₀
  let z := unitaryPoint D C v
  have hz : coord z.val place = (k.val : Mat) := by
    rw [pointMatrices_unitaryPoint]
    simp [v, k₀]
  have hz' : coord (z.val * s.val * z.val⁻¹) place = Y := by
    rw [pointMatrices_mul_apply, pointMatrices_mul_apply, hz, hk.eq]
    rw [mul_assoc, ← hz, pointMatrices_mul_inv, mul_one]
  refine ⟨z, ?_⟩
  change (witt).symm (coord (z.val * s.val * z.val⁻¹) place) = _
  rw [hz', hY]

/-- A normalized Witt Levi representative of a real point, together with the
norm-one conjugator and the inclusion of the resulting slice centralizer. -/
structure HarrisWittLeviRepresentative (γ : G) where
  conjugator : G₁
  point : P
  point_eq : (point : G) = (normalized σ (conjugator.val⁻¹ * γ * conjugator.val)).val
  point_mem : point ∈ harrisRealWittLeviSubgroup D C
  point_regular : IsRegularSemisimple D C (point : G)
  centralizer_lifts : ∀ x : sliceCentralizer D (conjugator.val⁻¹ * γ * conjugator.val),
    ∃ l : P, (l : G) = x.val.val ∧ l ∈ harrisRealWittLeviSubgroup D C

/-- Every regular non-elliptic real point has a normalized Witt Levi representative. -/
theorem nonempty_harrisWittLeviRepresentative (γ : G)
    (hγ : IsRegularSemisimple D C γ) (he : ¬ IsElliptic D C γ) :
    Nonempty (HarrisWittLeviRepresentative D C γ) := by
  obtain ⟨F₀⟩ := nonempty_nonEllipticFrame D C (hγ.isSemisimple D C) he
  obtain ⟨z, hz⟩ := exists_splitElement_witt_conjugacy D C F₀
  let s := F₀.splitElement
  let s' := z.val * s.val * z.val⁻¹
  let δ := z.val * γ * z.val⁻¹
  have hδeq : (z⁻¹ : G₁).val⁻¹ * γ * (z⁻¹ : G₁).val = δ := by
    change (z.val⁻¹)⁻¹ * γ * z.val⁻¹ = z.val * γ * z.val⁻¹
    rw [inv_inv]
  have hlevi (g : G) (hg : Commute g s') :
      ∃ p : P, (p : G) = g ∧ p ∈ harrisRealWittLeviSubgroup D C :=
    exists_harrisRealWittLevi_of_commute D C g s' (splitDiagonal a b 2) hz
      splitDiagonal_separates_weights hg
  have hsd : s ∈ sliceCentralizer D (F₀.deformed 0) :=
    F₀.splitPoint_mem_sliceCentralizer_deformed (Units.mk0 2 (by norm_num)) 0
  rw [NonEllipticFrame.deformed, F₀.rotation_zero, Subgroup.coe_one, mul_one] at hsd
  have hsγ : Commute s.val γ := (mem_sliceCentralizer_iff_commute D).mp hsd
  have hsδ : Commute s' δ := hsγ.map (MulAut.conj z.val)
  have hcentral : Commute s' (scalarPoint σ (scale σ δ)) :=
    Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ δ)).property _
  have hnorm : Commute (normalized σ δ).val s' := hcentral.symm.inv_left.mul_left hsδ.symm
  obtain ⟨p, hp, hpL⟩ := hlevi _ hnorm
  refine ⟨⟨z⁻¹, p, ?_, hpL, ?_, ?_⟩⟩
  · rw [hδeq]
    exact hp
  · rw [hp]
    apply isRegularSemisimple_normalized D C
    intro τ
    have hconj : IsConj γ δ := isConj_iff.mpr ⟨z.val, rfl⟩
    rw [← charpoly_eq_of_isStablyConjugate D C (isStablyConjugate_of_isConj D hconj) τ]
    exact hγ τ
  · rw [hδeq]
    intro x
    let y : G₁ := z⁻¹ * x.val * z
    have hx : Commute x.val.val δ := (mem_sliceCentralizer_iff_commute D).mp x.property
    have hy : Commute y.val γ := by
      simpa only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, y, δ,
        mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
        hx.map (MulAut.conj z.val⁻¹)
    have hys : Commute y.val s.val := (mem_sliceCentralizer_iff_commute D).mp
      (F₀.sliceCentralizer_le_splitPoint (Units.mk0 2 (by norm_num))
        ((mem_sliceCentralizer_iff_commute D).mpr hy))
    apply hlevi
    simpa only [MulAut.conj_apply, y, s', Subgroup.coe_mul, Subgroup.coe_inv,
      mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hys.map (MulAut.conj z.val)

end Langlands.Shimura.KottwitzReal
