import Langlands.Representation.Archimedean.SpecialLinearRegularWeights
import Langlands.Representation.Archimedean.GLBurnside

/-!
# The `𝔤𝔩_n` extension of a representation of `𝔰𝔩_n(ℂ)` of regular highest weight

A representation `σ` of `𝔰𝔩_n(ℂ)` extends to `𝔤𝔩_n(ℂ)` by letting the identity act by a
scalar: `glExtension σ c i j = σ(E_{ij} - δ_{ij}/n) + δ_{ij} c` satisfies the `𝔤𝔩_n` relations
(`isGLFamily_glExtension`). If `σ` is irreducible, has a highest weight vector of regular
highest weight `μ` (`HasRegularHighestWeight n σ`) and `𝔰𝔲(n)` acts by skew-adjoint operators,
then for `c = (∑ μ) / n` the extension is a regular weight family of highest weight `μ`
(`exists_isRegularWeightFamily`).
-/

noncomputable section

open scoped Matrix InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Matrix units of `𝔰𝔩_n` -/

section MatrixUnits

variable {n : ℕ}

theorem val_slMatrixUnit (i j : Fin n) :
    (slMatrixUnit n i j : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.single i j 1 - ((if i = j then 1 else 0) / n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [slMatrixUnit, val_slProjection, Fintype.card_fin]
  congr 3
  split_ifs with h
  · subst h
    exact Matrix.trace_single_eq_same _ _
  · exact Matrix.trace_single_eq_of_ne _ _ _ h

theorem val_slMatrixUnit_of_ne {i j : Fin n} (h : i ≠ j) :
    (slMatrixUnit n i j : Matrix (Fin n) (Fin n) ℂ) = Matrix.single i j 1 := by
  simp only [val_slMatrixUnit, h, ↓reduceIte, zero_div, zero_smul, sub_zero]

theorem slMatrixUnit_apply (i j a b : Fin n) :
    (slMatrixUnit n i j : Matrix (Fin n) (Fin n) ℂ) a b =
      (if a = i ∧ b = j then 1 else 0) - (if i = j ∧ a = b then 1 / (n : ℂ) else 0) := by
  rw [val_slMatrixUnit]
  simp only [Matrix.sub_apply, Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  congr 1
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

theorem lie_slMatrixUnit (i j k l : Fin n) :
    ⁅slMatrixUnit n i j, slMatrixUnit n k l⁆ =
      (if j = k then slMatrixUnit n i l else 0) - (if l = i then slMatrixUnit n k j else 0) := by
  show ⁅slMatrixUnit n i j, slProjection ℂ (Fin n) (Matrix.single k l 1)⁆ = _
  rw [lie_slProjection, val_slMatrixUnit, Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, GLReynolds.single_mul_single_one,
    GLReynolds.single_mul_single_one, map_sub]
  split_ifs <;> simp [slMatrixUnit]

theorem conjTranspose_slMatrixUnit (i j : Fin n) :
    (slMatrixUnit n i j : Matrix (Fin n) (Fin n) ℂ)ᴴ = slMatrixUnit n j i := by
  ext a b
  rw [Matrix.conjTranspose_apply, slMatrixUnit_apply, slMatrixUnit_apply]
  simp only [star_sub]
  congr 1
  · split_ifs <;> simp_all
  · by_cases h : i = j ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬(j = i ∧ a = b) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp only [h, h', ↓reduceIte, star_zero]

/-- A trace-zero matrix is the combination `∑ X_{ij} P(E_{ij})` of the projected matrix units. -/
theorem eq_sum_smul_slMatrixUnit (X : sl (Fin n) ℂ) :
    X = ∑ i, ∑ j, (X : Matrix (Fin n) (Fin n) ℂ) i j • slMatrixUnit n i j := by
  conv_lhs => rw [← slProjection_val X, Matrix.matrix_eq_sum_single (X : Matrix (Fin n) (Fin n) ℂ)]
  simp only [map_sum, slMatrixUnit]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

end MatrixUnits

/-! ## The extension -/

section Extension

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- The operators `σ(E_{ij} - δ_{ij}/n) + δ_{ij} c`: the representation `σ` of `𝔰𝔩_n(ℂ)`
extended to `𝔤𝔩_n(ℂ)` by letting the identity matrix act by `n c`. -/
def glExtension (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (c : ℂ) (i j : Fin n) :
    Module.End ℂ F :=
  σ (slMatrixUnit n i j) + (if i = j then c else 0) • (1 : Module.End ℂ F)

variable (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (c : ℂ)

theorem glExtension_of_ne {i j : Fin n} (h : i ≠ j) :
    glExtension σ c i j = σ (slMatrixUnit n i j) := by
  simp only [glExtension, h, ↓reduceIte, zero_smul, add_zero]

theorem isGLFamily_glExtension : IsGLFamily (glExtension σ c) := by
  intro i j k l
  have hσ : σ (slMatrixUnit n i j) * σ (slMatrixUnit n k l) =
      σ (slMatrixUnit n k l) * σ (slMatrixUnit n i j) +
        ((if j = k then σ (slMatrixUnit n i l) else 0) -
          (if l = i then σ (slMatrixUnit n k j) else 0)) := by
    have h := σ.map_lie (slMatrixUnit n i j) (slMatrixUnit n k l)
    rw [lie_slMatrixUnit, Ring.lie_def] at h
    rw [← sub_eq_iff_eq_add', ← h]
    split_ifs <;> simp
  have hd : ((if j = k then (if i = l then c else 0) else 0) : ℂ) =
      (if l = i then (if k = j then c else 0) else 0) := by
    by_cases hjk : j = k <;> by_cases hli : l = i
    · simp [hjk, hli]
    · simp [hjk, hli, Ne.symm hli]
    · simp [hjk, hli, Ne.symm hjk]
    · simp [hjk, hli]
  have e1 : (if j = k then glExtension σ c i l else 0) =
      (if j = k then σ (slMatrixUnit n i l) else 0) +
        (if j = k then (if i = l then c else 0) else 0) • (1 : Module.End ℂ F) := by
    by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [glExtension, hjk, hil]
  have e2 : (if l = i then glExtension σ c k j else 0) =
      (if l = i then σ (slMatrixUnit n k j) else 0) +
        (if l = i then (if k = j then c else 0) else 0) • (1 : Module.End ℂ F) := by
    by_cases hli : l = i <;> by_cases hkj : k = j <;> simp [glExtension, hli, hkj]
  rw [e1, e2, hd]
  simp only [glExtension, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul, hσ]
  rw [mul_comm (if k = l then c else 0)]
  abel

/-- `σ(X) = ∑ X_{ij} e_{ij}` for the extension `e`: the scalar parts cancel since `X` has
trace zero. -/
theorem sum_smul_glExtension (X : sl (Fin n) ℂ) :
    σ X = ∑ i, ∑ j, (X : Matrix (Fin n) (Fin n) ℂ) i j • glExtension σ c i j := by
  have htr : ∑ i, (X : Matrix (Fin n) (Fin n) ℂ) i i = 0 := X.2
  conv_lhs => rw [eq_sum_smul_slMatrixUnit X]
  simp only [map_sum, map_smul, glExtension, smul_add, sum_add_distrib, smul_smul]
  rw [left_eq_add]
  have : ∀ i, ∑ j, ((X : Matrix (Fin n) (Fin n) ℂ) i j * if i = j then c else 0) •
      (1 : Module.End ℂ F) = ((X : Matrix (Fin n) (Fin n) ℂ) i i * c) • 1 := by
    intro i
    simp [mul_ite]
  simp only [this, ← sum_smul, ← sum_mul, htr, zero_mul, zero_smul]

end Extension

/-! ## The highest weight vector -/

section HighestWeight

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]
  (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F)

/-- The highest weight vector of `σ` is a highest weight vector of weight `μ` for the extension
with `c = (∑ μ) / n`. -/
theorem mem_hwSpace_glExtension {v : F} {μ : Fin n → ℤ}
    (hup : ∀ X : sl (Fin n) ℂ, (∀ i j : Fin n, j ≤ i → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0) →
      σ X v = 0)
    (hdiag : ∀ X : sl (Fin n) ℂ, (∀ i j : Fin n, i ≠ j → (X : Matrix (Fin n) (Fin n) ℂ) i j = 0) →
      σ X v = (∑ k : Fin n, (μ k : ℂ) * (X : Matrix (Fin n) (Fin n) ℂ) k k) • v) :
    v ∈ hwSpace univ (glExtension σ ((∑ k, (μ k : ℂ)) / n)) μ := by
  rw [mem_hwSpace]
  refine ⟨fun k => ?_, fun i j _ hij => ?_⟩
  · have hX : ∀ a b : Fin n, a ≠ b → (slMatrixUnit n k k : Matrix (Fin n) (Fin n) ℂ) a b = 0 := by
      intro a b hab
      rw [slMatrixUnit_apply]
      have h1 : ¬(a = k ∧ b = k) := fun h => hab (h.1.trans h.2.symm)
      simp [h1, hab]
    have hsum : ∑ x : Fin n, (μ x : ℂ) * (slMatrixUnit n k k : Matrix (Fin n) (Fin n) ℂ) x x =
        μ k - (∑ x, (μ x : ℂ)) / n := by
      simp only [slMatrixUnit_apply, and_self, mul_sub, sum_sub_distrib, mul_ite,
        mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← sum_mul, mul_one_div]
    rw [glExtension, LinearMap.add_apply, hdiag _ hX, hsum]
    simp only [↓reduceIte, LinearMap.smul_apply, Module.End.one_apply, ← add_smul]
    congr 1
    ring
  · rw [glExtension_of_ne σ _ (ne_of_lt hij)]
    refine hup _ fun a b hba => ?_
    rw [val_slMatrixUnit_of_ne (ne_of_lt hij), Matrix.single_apply]
    have : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hba (not_le.mpr hij)
    simp only [this, ↓reduceIte]

end HighestWeight

/-! ## Unitarity -/

section Unitary

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F)

/-- If every skew-Hermitian `X` acts skew-adjointly, then `σ(X)` and `σ(Xᴴ)` are adjoint. -/
theorem inner_apply_eq_of_conjTranspose
    (hσ : ∀ X : sl (Fin n) ℂ, (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, ⟪σ X u, w⟫_ℂ + ⟪u, σ X w⟫_ℂ = 0)
    {X Y : sl (Fin n) ℂ} (hXY : (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = Y) (u w : F) :
    ⟪σ X u, w⟫_ℂ = ⟪u, σ Y w⟫_ℂ := by
  have hYX : (Y : Matrix (Fin n) (Fin n) ℂ)ᴴ = X := by
    rw [← hXY, Matrix.conjTranspose_conjTranspose]
  have h1 := hσ (X - Y) (by
    rw [AddSubgroupClass.coe_sub, Matrix.conjTranspose_sub, hXY, hYX, neg_sub]) u w
  have h2 := hσ (Complex.I • (X + Y)) (by
    rw [SetLike.val_smul, AddMemClass.coe_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      hXY, hYX, Complex.star_def, Complex.conj_I, neg_smul,
      add_comm (Y : Matrix (Fin n) (Fin n) ℂ)]) u w
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_I] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 + (Complex.I / 2) * h2 +
    ((⟪σ X u, w⟫_ℂ + ⟪σ Y u, w⟫_ℂ) - (⟪u, σ X w⟫_ℂ + ⟪u, σ Y w⟫_ℂ)) / 2 * Complex.I_mul_I

/-- With a real scalar `c`, the extension of a representation on which the skew-Hermitian
matrices act skew-adjointly satisfies `e_{ij}^* = e_{ji}`. -/
theorem isUnitaryFamily_glExtension
    (hσ : ∀ X : sl (Fin n) ℂ, (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, ⟪σ X u, w⟫_ℂ + ⟪u, σ X w⟫_ℂ = 0)
    {c : ℂ} (hc : (starRingEnd ℂ) c = c) : IsUnitaryFamily (glExtension σ c) := by
  intro i j u w
  have key := inner_apply_eq_of_conjTranspose σ hσ (conjTranspose_slMatrixUnit i j) u w
  by_cases h : i = j
  · subst h
    simp [glExtension, hc, key, mul_comm]
  · rw [glExtension_of_ne σ c h, glExtension_of_ne σ c (Ne.symm h), key]

end Unitary

/-! ## Irreducible representations of regular highest weight -/

section Irreducible

variable {n : ℕ} {F : Type*} [AddCommGroup F] [Module ℂ F]
  (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F)

/-- For irreducible `σ`, the lowering closure of a nonzero space of highest weight vectors of the
extension is the whole space. -/
theorem lowerSpan_hwSpace_eq_top (hirr : IsIrreducibleLieRepresentation σ) (c : ℂ)
    {μ : Fin n → ℤ} {v : F} (hv : v ∈ hwSpace univ (glExtension σ c) μ) (hv0 : v ≠ 0) :
    lowerSpan univ (glExtension σ c) (hwSpace univ (glExtension σ c) μ) = ⊤ := by
  have he := isGLFamily_glExtension σ c
  rcases hirr.2 (lowerSpan univ (glExtension σ c) (hwSpace univ (glExtension σ c) μ))
      (fun X w hw => by
      rw [sum_smul_glExtension σ c X, LinearMap.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [LinearMap.sum_apply]
      refine sum_mem fun j _ => ?_
      rw [LinearMap.smul_apply]
      exact Submodule.smul_mem _ _
        (apply_mem_lowerSpan he (hwSpace_stable μ) hw (sameBlock_univ i j))) with h | h
  · exact absurd ((Submodule.eq_bot_iff _).mp h v (le_lowerSpan hv)) hv0
  · exact h

/-- For irreducible `σ` with a nonzero highest weight vector of weight `l` for the extension, the
Casimir `∑ e_{ij} e_{ji}` of the extension is the scalar `blockValue univ l`. -/
theorem blockCasimir_univ_glExtension (hirr : IsIrreducibleLieRepresentation σ) (c : ℂ)
    {l : Fin n → ℤ} {v : F} (hv : v ∈ hwSpace univ (glExtension σ c) l) (hv0 : v ≠ 0) :
    blockCasimir univ (glExtension σ c) = (blockValue univ l : ℂ) • 1 := by
  have he := isGLFamily_glExtension σ c
  have hU : lowerSpan univ (glExtension σ c) (hwSpace univ (glExtension σ c) l) ≤
      LinearMap.ker (blockCasimir univ (glExtension σ c) - (blockValue univ l : ℂ) • 1) := by
    refine lowerSpan_le (fun x hx => ?_) (fun i j _ _ x hx => ?_)
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        he.blockCasimir_univ_apply_of_mem_hwSpace hx, sub_self]
    · have hcomm := (he.commute_blockCasimir univ (sameBlock_univ i j)).eq
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        at hx ⊢
      rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, ← map_smul, ← map_sub, hx,
        map_zero]
  rw [lowerSpan_hwSpace_eq_top σ hirr c hv hv0, top_le_iff, LinearMap.ker_eq_top,
    sub_eq_zero] at hU
  exact hU

end Irreducible

section Regular

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The extension of an irreducible representation of regular highest weight.** If `σ` is
irreducible with a vector of regular highest weight `μ` and the skew-Hermitian matrices act
skew-adjointly, then for `c = (∑ μ) / n` the extension `glExtension σ c` is a regular weight
family of highest weight `μ`. -/
theorem exists_isRegularWeightFamily (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (hirr : IsIrreducibleLieRepresentation σ)
    (hreg : HasRegularHighestWeight n σ)
    (hσ : ∀ X : sl (Fin n) ℂ, (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, ⟪σ X u, w⟫_ℂ + ⟪u, σ X w⟫_ℂ = 0) :
    ∃ (c : ℂ) (l : Fin n → ℤ), IsRegularWeightFamily (glExtension σ c) l := by
  obtain ⟨v, hv0, μ, hμ, hup, hdiag⟩ := hreg
  have hv := mem_hwSpace_glExtension σ hup hdiag
  refine ⟨(∑ k, (μ k : ℂ)) / n, μ, isGLFamily_glExtension σ _,
    isUnitaryFamily_glExtension σ hσ ?_, hμ, ?_, blockCasimir_univ_glExtension σ hirr _ hv hv0⟩
  · simp [map_sum, map_div₀]
  · rw [eq_top_iff, ← lowerSpan_hwSpace_eq_top σ hirr _ hv hv0]
    exact (isGLFamily_glExtension σ _).lowerSpan_le_wtDom fun x hx => (mem_hwSpace.mp hx).1

end Regular

end Langlands.Archimedean
