import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryAxis

/-! # Normalized diagonal coordinates on the full split dual -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair

open Langlands.RealReductive Langlands.Shimura Langlands.GeneralLinear
  Langlands.NormalizedIntertwining.Archimedean SmoothModel SelfDualBlocks Module
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

variable {n : ℕ} {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)

/-- A unit of log normalized absolute value in the `i`th entry. -/
def entryVector (i : Fin n) : P.pair.splitPart :=
  (finrank ℝ K : ℝ)⁻¹ • (⟨Matrix.single i i 1,by
    apply P.complete_minimal _ (ArchimedeanGLFactor.mem_glLie _ hu _)
    · rw [hd]
      change (Matrix.single i i (1 : K)).conjTranspose = _
      simp
    · intro Y hY
      have hy := (P.scalar_of_injective completeLabel_strictMono.injective _ hY).1
      rw [← hy.diagonal_diag]
      ext a b
      simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.single_apply]
      split
      · next h => rw [← h.1,← h.2,mul_one,one_mul]
      · rw [mul_zero,zero_mul]⟩ : P.pair.splitPart)

/-- Recover the `n` exponents of a split parameter in normalized absolute values. -/
def entryCoordinates (z : P.pair.ComplexDual) (i : Fin n) : ℂ := z (P.entryVector hu hd i)

theorem entryCoordinates_entryParameter (u : Fin n → ℂ) :
    P.entryCoordinates hu hd (P.entryParameter u) = u := by
  funext i
  have hf : (finrank ℝ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := K)).ne'
  rw [entryCoordinates,entryParameter_apply,entryVector,Submodule.coe_smul,smul_inv_smul₀ hf]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · simp

theorem sum_entryVector (X : P.pair.splitPart) :
    (∑ k, RCLike.re (((finrank ℝ K : ℝ) • X.val) k k) • P.entryVector hu hd k) = X := by
  have hf : (finrank ℝ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℝ) (M := K)).ne'
  apply Subtype.ext
  rw [Submodule.coe_sum]
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst j
      rw [Submodule.coe_smul,entryVector,Submodule.coe_smul,Matrix.smul_apply,Matrix.smul_apply,
        Matrix.smul_apply,RCLike.smul_re,mul_smul,smul_comm,smul_inv_smul₀ hf]
      change RCLike.re (X.val i i) • Matrix.single i i (1 : K) i i = _
      simp [RCLike.real_smul_eq_coe_mul,SplitBlock.diag_real (P := P) hd]
    · have hx := (P.scalar_of_injective completeLabel_strictMono.injective _ X.property).1
      simp [entryVector,h,hx h]
  · intro k _ hki
    simp [entryVector,hki]
  · simp

theorem entryParameter_entryCoordinates (z : P.pair.ComplexDual) :
    P.entryParameter (P.entryCoordinates hu hd z) = z := by
  apply DFunLike.ext
  intro X
  rw [entryParameter_apply]
  conv_rhs => rw [← P.sum_entryVector hu hd X,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [entryCoordinates,map_smul,Complex.real_smul,mul_comm]

/-- Coordinates for the whole meromorphic family, including the central direction. -/
def entryEquivalence : (Fin n → ℂ) ≃ P.pair.ComplexDual where
  toFun := P.entryParameter
  invFun := P.entryCoordinates hu hd
  left_inv := P.entryCoordinates_entryParameter hu hd
  right_inv := P.entryParameter_entryCoordinates hu hd

theorem entryCoordinates_axis
    (h : ∀ p : Equiv.Perm (Fin n), Transports P.pair.leviSubgroup P.pair.leviSubgroup (titsLift K p))
    {D : RootSpectrum P.pair} {a : ℝˣ} {σ : HilbertRepresentation P.pair.zeroLeviSubgroup}
    (d : D.Detected σ a) (z : P.pair.ComplexDual) {i j : Fin n} (hij : i ≠ j) :
    z (D.axis (P.entryRay i j)) = P.entryCoordinates hu hd z i - P.entryCoordinates hu hd z j := by
  have he := P.entryParameter_axis hu hd h d (P.entryCoordinates hu hd z) hij
  rw [P.entryParameter_entryCoordinates hu hd z] at he
  exact he

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.FlagPair
