import Langlands.Endoscopy.Real.RealOddBlocksStatement
import Langlands.Endoscopy.Real.OrthogonalBlockExistenceStatement
import Langlands.Endoscopy.Real.OrthogonalSectionProof
import Langlands.Correspondence.AssemblyDeterminant

/-! # The discriminant constraint for real orthogonal Weil parameters -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil Module

variable {n : ℕ} {r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ}

/-- On a line the scalar on the lift is also its determinant. -/
theorem IsRealLine.det_j {a : ℂ} (h : IsRealLine r a) :
    LinearMap.det (columnRep r j) = a := by
  have he : columnRep r j = a • (1 : Module.End ℂ (Fin n → ℂ)) := LinearMap.ext h.2.2
  rw [he, LinearMap.det_smul, map_one, mul_one, Module.finrank_fin_fun, h.1, pow_one]

/-- The standard lift interchanges a complex eigenvector and its translate
on every irreducible orthogonal plane. -/
theorem exists_j_swap_basis (hirr : (columnRep r).IsIrreducible)
    (hp : HasParity (.untwisted RealWeil) r 1) (hn : n = 2) :
    ∃ b : Basis (Fin 2) ℂ (Fin n → ℂ),
      (∀ z, ∃ c : ℂ, columnRep r (ofComplex z) (b 0) = c • b 0) ∧
      columnRep r j (b 0) = b 1 ∧ columnRep r j (b 1) = b 0 := by
  let ρ := columnRep r
  obtain ⟨v, hv, he, hs⟩ := exists_spanning_pair ρ hirr
  obtain ⟨B, ⟨hB, hi⟩, hsymm⟩ := hp.2
  have hj : ρ j (ρ j v) = v := by
    by_cases h : B v v = 0
    · have hpair : B v (ρ j v) ≠ 0 := by
        intro hz
        apply hv
        apply hB.1
        intro y
        have hy : y ∈ Submodule.span ℂ ({v, ρ j v} : Set _) := hs.symm ▸ Submodule.mem_top
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
        simp [map_add, map_smul, h, hz]
      obtain ⟨c, hc⟩ := he (-1)
      have hjj : ρ j (ρ j v) = c • v := by
        rw [← Module.End.mul_apply, ← map_mul, j_sq, hc]
      have hsym : B v (ρ j v) = B (ρ j v) v := by
        simpa [ConjugationData.untwisted] using hsymm v (ρ j v)
      have hfix : B (ρ j v) (ρ j (ρ j v)) = B v (ρ j v) := hi j v (ρ j v)
      rw [hjj, map_smul, smul_eq_mul, ← hsym] at hfix
      have hc1 := mul_right_cancel₀ hpair (hfix.trans (one_mul _).symm)
      rw [hjj, hc1, one_smul]
    · let t : ComplexWeil := Units.mk0 Complex.I Complex.I_ne_zero
      have ht : t * t = -1 := Units.ext (by simp [t])
      obtain ⟨c, hc⟩ := he t
      have hfix : B (ρ (ofComplex t) v) (ρ (ofComplex t) v) = B v v := hi _ _ _
      rw [hc, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at hfix
      have hc1 := mul_right_cancel₀ h (hfix.trans (one_mul _).symm)
      rw [← Module.End.mul_apply, ← map_mul, j_sq, ← ht, map_mul, map_mul,
        Module.End.mul_apply, hc, map_smul, hc, smul_smul, hc1, one_smul]
  let f : Fin 2 → (Fin n → ℂ) := ![v, ρ j v]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rw [← hs]
    apply Submodule.span_mono
    rintro x (rfl | hx)
    · exact ⟨0, rfl⟩
    · exact ⟨1, hx.symm⟩
  let b := basisOfTopLeSpanOfCardEqFinrank f hspan (by simp [hn])
  have hb : ⇑b = f := coe_basisOfTopLeSpanOfCardEqFinrank ..
  refine ⟨b, ?_⟩
  rw [hb]
  exact ⟨he, rfl, hj⟩

theorem det_j_plane (hirr : (columnRep r).IsIrreducible)
    (hp : HasParity (.untwisted RealWeil) r 1) (hn : n = 2) :
    LinearMap.det (columnRep r j) = -1 := by
  obtain ⟨b, _, h₀, h₁⟩ := exists_j_swap_basis hirr hp hn
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h₀, h₁]

variable {m t : ℕ} {χ : RealWeil →* ℤˣ}

/-- The section character is the product of the actual constituent determinants. -/
theorem OrthogonalBlocks.det_product {φ : OrthogonalSection m χ}
    (D : OrthogonalBlocks φ.toFull (Fin t)) (w : RealWeil) :
    ((χ w : ℤ) : ℂ) = ∏ i, LinearMap.det (columnRep (D.block i) w) := by
  obtain ⟨e, he⟩ := (orthogonalSection m χ).1
  have h := (e φ).property w
  rw [he] at h
  rw [← h]
  change (LinearEquiv.det (φ.toFull w).val).val = _
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ D.coord,
    ← Correspondence.AssemblyDeterminant.det_piMap_fin t (fun i => Fin (D.dim i) → ℂ)]
  apply congrArg LinearMap.det
  apply LinearMap.ext
  intro x
  funext i
  change D.coord ((φ.toFull w).val (D.coord.symm x)) i = columnRep (D.block i) w (x i)
  rw [D.equivariant, D.coord.apply_symm_apply]

/-- Conjugation on the square roots reads the ordinary sign of the real unit. -/
theorem realDiscriminant_j (d : ℝˣ) (a : ℂ) (ha : a ^ 2 = algebraMap ℝ ℂ d.val) :
    realDiscriminant d a ha j = if 0 < d.val then 1 else -1 := by
  classical
  have hre := congrArg Complex.re ha
  have him := congrArg Complex.im ha
  change (a ^ 2).re = d.val at hre
  change (a ^ 2).im = 0 at him
  rw [sq, Complex.mul_re] at hre
  rw [sq, Complex.mul_im] at him
  have heq : Complex.conjAe a = a ↔ 0 < d.val := by
    change starRingEnd ℂ a = a ↔ _
    rw [Complex.conj_eq_iff_im]
    constructor
    · intro h
      apply lt_of_le_of_ne _ d.ne_zero.symm
      nlinarith [sq_nonneg a.re]
    · intro hd
      have h : a.re * a.im = 0 := by nlinarith
      exact (mul_eq_zero.mp h).resolve_left (fun he => by nlinarith [sq_nonneg a.im])
  change (if Complex.conjAe a = a then (1 : ℤˣ) else -1) = _
  simp only [heq]

/-- The sign condition on the even orthogonal discriminant, with dimension
`2 * (m + 1)`. No stability assumption is imposed. -/
def RealDiscreteDiscriminantStatement : Prop :=
  ∀ {m t : ℕ} {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection m χ),
    OrthogonalBlocks φ.toFull (Fin t) → χ j = (-1 : ℤˣ) ^ (m + 1)

/-- The discriminant sign condition for a real L-parameter with finite
centralizer in the dual group. -/
theorem RealDiscreteDiscriminantStatement.sign (h : RealDiscreteDiscriminantStatement)
    (hb : OrthogonalBlockExistenceStatement.{0}) (hc : CommutingSemisimplicityStatement.{0,0,0})
    {d : ℝˣ} {a : ℂ} {ha : a ^ 2 = algebraMap ℝ ℂ d.val}
    (φ : OrthogonalSection m (realDiscriminant d a ha))
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) (hf : Finite φ.dualCentralizer) :
    0 < (-1 : ℝ) ^ (m + 1) * d.val := by
  obtain ⟨_, ⟨D⟩⟩ := (hb.realWeil orthogonalSection hc φ hφ).mp hf
  have hχ := h φ D
  rw [realDiscriminant_j] at hχ
  have ht := congrArg (fun z : ℤˣ => ((z : ℤ) : ℝ)) hχ
  split at ht
  · simp only [Units.val_one, Int.cast_one, Units.val_pow_eq_pow_val, Units.val_neg,
      Int.cast_pow, Int.cast_neg] at ht
    rwa [← ht, one_mul]
  · simp only [Units.val_one, Int.cast_one, Units.val_pow_eq_pow_val, Units.val_neg,
      Int.cast_pow, Int.cast_neg] at ht
    rw [← ht, neg_one_mul]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) d.ne_zero)

end Langlands.Endoscopy.Real
