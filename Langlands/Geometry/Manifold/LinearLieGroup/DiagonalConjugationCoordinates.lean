import Langlands.Geometry.Manifold.LinearLieGroup.ContractedConjugationCoordinates
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Rescaling a diagonal adjoint action -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.LinearLieGroup.IsExpLieAlgebra

private def leftFactor (k : ℤ) (c : ℂ) (s : ℝ) : ℂ :=
  if k < 0 then c⁻¹ else if 0 < k then -(s : ℂ) ^ k.toNat
  else if c = 1 then 0 else (c - 1)⁻¹

private def rightFactor (k : ℤ) (c : ℂ) (s : ℝ) : ℂ :=
  if k < 0 then (s : ℂ) ^ (-k).toNat * c⁻¹ else if 0 < k then -1
  else if c = 1 then 0 else (c - 1)⁻¹

private def fixedFactor (k : ℤ) (c : ℂ) : ℂ :=
  if k = 0 ∧ c = 1 then 1 else 0

private theorem contDiff_leftFactor (k : ℤ) (c : ℂ) :
    ContDiff ℝ 1 (leftFactor k c) := by
  unfold leftFactor
  split_ifs
  · exact contDiff_const
  · exact (Complex.ofRealCLM.contDiff.pow _).neg
  · exact contDiff_const
  · exact contDiff_const

private theorem contDiff_rightFactor (k : ℤ) (c : ℂ) :
    ContDiff ℝ 1 (rightFactor k c) := by
  unfold rightFactor
  split_ifs
  · exact (Complex.ofRealCLM.contDiff.pow _).mul contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem factor_sum (k : ℤ) (c : ℂ) (hc : c ≠ 0) :
    c * leftFactor k c 0 + fixedFactor k c - rightFactor k c 0 = 1 := by
  by_cases hn : k < 0
  · have hpos : 0 < (-k).toNat := by omega
    simp [leftFactor, rightFactor, fixedFactor, hn, hn.ne, hpos.ne', hc]
  by_cases hp : 0 < k
  · have hpos : 0 < k.toNat := by omega
    simp [leftFactor, rightFactor, fixedFactor, hn, hp, hp.ne', hpos.ne']
  have hk : k = 0 := by omega
  subst k
  by_cases he : c = 1
  · simp [leftFactor, rightFactor, fixedFactor, he]
  simp only [leftFactor, rightFactor, fixedFactor, lt_self_iff_false, ite_false, he, and_false,
    add_zero]
  calc
    _ = (c - 1) * (c - 1)⁻¹ := by ring
    _ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr he)

private theorem factor_conjugation (k : ℤ) (c : ℂ) (t : ℝ) :
    (Real.exp ((k : ℝ) * t) : ℂ) * leftFactor k c (Real.exp (-t)) =
      rightFactor k c (Real.exp (-t)) := by
  by_cases hn : k < 0
  · have hk : ((-k).toNat : ℝ) = -(k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k)
    have ht : (Real.exp (-t) : ℂ) ^ (-k).toNat = (Real.exp ((k : ℝ) * t) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, hk, neg_mul_neg]
    rw [leftFactor, rightFactor, ite_eq_left hn, ite_eq_left hn, ht]
  by_cases hp : 0 < k
  · have hk : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hp.le
    have ht : (Real.exp ((k : ℝ) * t) : ℂ) * (Real.exp (-t) : ℂ) ^ k.toNat = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.exp_nat_mul,
        hk, ← Real.exp_add, ← mul_add, add_neg_cancel, mul_zero,
        Real.exp_zero, Complex.ofReal_one]
    simp only [leftFactor, rightFactor, ite_eq_right hn, ite_eq_left hp, mul_neg, ht]
  have hk : k = 0 := by omega
  subst k
  simp [leftFactor, rightFactor]

variable {ι : Type*} [Fintype ι]

private def coordinateScale (c : ι → ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x j => c j * x j
      map_add' := fun x y => funext fun j => mul_add (c j) (x j) (y j)
      map_smul' := fun u x => funext fun j => mul_smul_comm u (c j) (x j) }

private theorem coordinateScale_apply (c x : ι → ℂ) (j : ι) :
    coordinateScale c x j = c j * x j := rfl

private theorem contDiff_coordinateScale {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (E : B →L[ℝ] (ι → ℂ)) (f : ι → ℝ → ℂ) (hf : ∀ j, ContDiff ℝ 1 (f j)) :
    ContDiff ℝ 1 (fun p : ℝ × B => coordinateScale (fun j => f j p.1) (E p.2)) := by
  apply contDiff_pi.mpr
  intro j
  simp only [coordinateScale_apply]
  exact ((hf j).comp contDiff_fst).mul
    ((ContinuousLinearMap.proj j).contDiff.comp (E.contDiff.comp contDiff_snd))

private theorem hasFDerivAt_coordinateScale {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (E : B →L[ℝ] (ι → ℂ)) (f : ι → ℝ → ℂ) (hf : ∀ j, ContDiff ℝ 1 (f j)) :
    HasFDerivAt (fun p : ℝ × B => coordinateScale (fun j => f j p.1) (E p.2))
      (((coordinateScale (fun j => f j 0)).comp E).comp
        (ContinuousLinearMap.snd ℝ ℝ B)) 0 := by
  apply hasFDerivAt_pi''
  intro j
  let e := (ContinuousLinearMap.proj j).comp (E.comp (ContinuousLinearMap.snd ℝ ℝ B))
  have h₁ : DifferentiableAt ℝ (fun p : ℝ × B => f j p.1) 0 :=
    ((hf j).comp contDiff_fst).differentiable one_ne_zero 0
  have h₂ : HasFDerivAt (fun p : ℝ × B => E p.2 j) e 0 := e.hasFDerivAt
  have hd := h₁.hasFDerivAt.fun_mul h₂
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp [e, coordinateScale_apply, smul_eq_mul]

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)

private abbrev conjugate (g : G) (X : 𝔸) : 𝔸 :=
  (g.val : 𝔸) * X * ((g.val⁻¹ : 𝔸ˣ) : 𝔸)

/-- Diagonal adjoint actions with integral real split weights admit local
conjugacy coordinates at the contracted parameter `exp (-t)`. -/
def DiagonalConjugationCoordinatesStatement
    {ι : Type*} [Fintype ι] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    [FiniteDimensional ℝ 𝔸] {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤) : Prop :=
  ∀ (a : ℝ → G) (g : G) (E : 𝔸 ≃ₗ[ℝ] (ι → ℂ)) (k : ι → ℤ) (c : ι → ℂ)
    (P : 𝔸 →L[ℝ] 𝔤),
    (∀ X : 𝔤, P X = X) → (∀ j, c j ≠ 0) →
    (∀ t X, P (conjugate (a t) X) = h.adjoint (a t) (P X)) →
    (∀ X, P (conjugate g⁻¹ X) = h.adjoint g⁻¹ (P X)) →
    (∀ t X j, E (conjugate (a t) X) j = (Real.exp ((k j : ℝ) * t) : ℂ) * E X j) →
    (∀ X j, E (conjugate g⁻¹ X) j = c j * E X j) →
    ∃ (D : 𝔤 →L[ℝ] 𝔤) (e : OpenPartialHomeomorph (ℝ × 𝔤) (ℝ × G)),
      (∀ X, h.adjoint g⁻¹ (D X) = D X) ∧ (∀ t X, h.adjoint (a t) (D X) = D X) ∧
      (0 : ℝ × 𝔤) ∈ e.source ∧ (0, g) ∈ e.target ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ ∀ t, p.1 = Real.exp (-t) →
        IsConj (a t * (g * h.expG (D p.2))) (a t * (e p).2)

theorem diagonalConjugationCoordinates : h.DiagonalConjugationCoordinatesStatement (ι := ι) := by
  intro a g E k c P hP hc hPa hPg hEa hEg
  let e := E.toContinuousLinearEquiv
  let toLie := P.comp e.symm.toContinuousLinearMap
  let fromLie := e.toContinuousLinearMap.comp 𝔤.subtypeL
  let l (j : ι) := leftFactor (k j) (c j)
  let r (j : ι) := rightFactor (k j) (c j)
  let d (j : ι) := fixedFactor (k j) (c j)
  let L (p : ℝ × 𝔤) := toLie (coordinateScale (fun j => l j p.1) (fromLie p.2))
  let R (p : ℝ × 𝔤) := toLie (coordinateScale (fun j => r j p.1) (fromLie p.2))
  let L₀ := toLie.comp ((coordinateScale (fun j => l j 0)).comp fromLie)
  let R₀ := toLie.comp ((coordinateScale (fun j => r j 0)).comp fromLie)
  let D := toLie.comp ((coordinateScale d).comp fromLie)
  let lift (f : ι → ℂ) (X : 𝔤) : 𝔸 := e.symm (coordinateScale f (fromLie X))
  have he (f : ι → ℂ) (X : 𝔤) (j : ι) : E (lift f X) j = f j * E X j := by
    change e (e.symm (coordinateScale f (fromLie X))) j = _
    rw [e.apply_symm_apply, coordinateScale_apply]
    rfl
  have hL : ContDiff ℝ 1 L :=
    toLie.contDiff.comp (contDiff_coordinateScale fromLie l fun j => contDiff_leftFactor (k j) (c j))
  have hR : ContDiff ℝ 1 R :=
    toLie.contDiff.comp (contDiff_coordinateScale fromLie r fun j => contDiff_rightFactor (k j) (c j))
  have hL₀ : L 0 = 0 := by simp [L]
  have hR₀ : R 0 = 0 := by simp [R]
  have hdL : HasFDerivAt L (L₀.comp (ContinuousLinearMap.snd ℝ ℝ 𝔤)) 0 :=
    (toLie.hasFDerivAt.comp 0
      (hasFDerivAt_coordinateScale fromLie l fun j => contDiff_leftFactor (k j) (c j))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hdR : HasFDerivAt R (R₀.comp (ContinuousLinearMap.snd ℝ ℝ 𝔤)) 0 :=
    (toLie.hasFDerivAt.comp 0
      (hasFDerivAt_coordinateScale fromLie r fun j => contDiff_rightFactor (k j) (c j))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have hsum (X : 𝔤) : h.adjoint g⁻¹ (L₀ X) + D X - R₀ X = X := by
    change h.adjoint g⁻¹ (P (lift (fun j => l j 0) X)) + P (lift d X) -
      P (lift (fun j => r j 0) X) = X
    rw [← hPg, ← map_add, ← map_sub]
    refine (congrArg P (E.injective ?_)).trans (hP X)
    funext j
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hEg, he]
    calc
      _ = (c j * l j 0 + d j - r j 0) * E X j := by ring
      _ = E X j := by rw [show c j * l j 0 + d j - r j 0 = 1 from factor_sum (k j) (c j) (hc j),
        one_mul]
  have had (t : ℝ) (X : 𝔤) : h.adjoint (a t) (L (Real.exp (-t), X)) = R (Real.exp (-t), X) := by
    change h.adjoint (a t) (P (lift (fun j => l j (Real.exp (-t))) X)) =
      P (lift (fun j => r j (Real.exp (-t))) X)
    rw [← hPa]
    apply congrArg P
    apply E.injective
    funext j
    rw [hEa, he, he, ← mul_assoc, show (Real.exp ((k j : ℝ) * t) : ℂ) * l j (Real.exp (-t)) =
      r j (Real.exp (-t)) from factor_conjugation (k j) (c j) t]
  have hDg (X : 𝔤) : h.adjoint g⁻¹ (D X) = D X := by
    change h.adjoint g⁻¹ (P (lift d X)) = P (lift d X)
    rw [← hPg]
    apply congrArg P
    apply E.injective
    funext j
    rw [hEg, he]
    by_cases hj : k j = 0 ∧ c j = 1 <;> simp [d, fixedFactor, hj]
  have hDa (t : ℝ) (X : 𝔤) : h.adjoint (a t) (D X) = D X := by
    change h.adjoint (a t) (P (lift d X)) = P (lift d X)
    rw [← hPa]
    apply congrArg P
    apply E.injective
    funext j
    rw [hEa, he]
    by_cases hj : k j = 0 ∧ c j = 1 <;> simp [d, fixedFactor, hj]
  obtain ⟨i, hi₀, hig, hi⟩ :=
    h.contractedConjugationCoordinates a (fun t => Real.exp (-t)) g L R L₀ R₀ D
      hL hR hL₀ hR₀ hdL hdR hsum had
  exact ⟨D, i, hDg, hDa, hi₀, hig, hi⟩

end Langlands.LinearLieGroup.IsExpLieAlgebra
