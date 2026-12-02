import Langlands.Shimura.Unitary.HarrisScalarAtDistinguished
import Langlands.Shimura.Unitary.HarrisTangentCurves

/-! # The tangent space of the scalar-at-distinguished subgroup -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open NormedSpace
open scoped Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

/-- The subspace of the Harris Lie algebra with scalar matrix at the distinguished place. -/
def harrisScalarLieAtDistinguished (n : ℕ) (I : Type*) [DecidableEq I] (d : I) :
    Submodule ℂ (HarrisLieAlgebra n I) where
  carrier := {x | ∃ z : ℂ, x.matrices d = z • (1 : Matrix (Fin n) (Fin n) ℂ)}
  zero_mem' := ⟨0, by change (0 : Matrix (Fin n) (Fin n) ℂ) = (0 : ℂ) • _; simp⟩
  add_mem' {x y} := by
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z + w, ?_⟩
    change x.matrices d + y.matrices d = (z + w) • (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [hz, hw, add_smul]
  smul_mem' a x := by
    rintro ⟨z, hz⟩
    refine ⟨a * z, ?_⟩
    change a • x.matrices d = (a * z) • (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [hz, mul_smul]

/-- Removing the distinguished traceless component leaves a matrix that is scalar at `d`. -/
theorem sub_harrisDistinguishedLie_mem_scalarLie (x : HarrisLieAlgebra n I) :
    x - harrisDistinguishedLie d (slProjection ℂ (Fin n) (x.matrices d)) ∈
      harrisScalarLieAtDistinguished n I d := by
  refine ⟨Matrix.trace (x.matrices d) / Fintype.card (Fin n), ?_⟩
  simp [sub_sub_cancel]

private theorem harrisLieConjugation_mem_scalarLie {x : HarrisLieAlgebra n I}
    (hx : x ∈ harrisScalarLieAtDistinguished n I d) :
    harrisLieConjugation n I d x ∈ harrisScalarLieAtDistinguished n I d := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨star x.factor - star z, ?_⟩
  rw [harrisLieConjugation_matrices]
  change star x.factor • (1 : Matrix (Fin n) (Fin n) ℂ) -
    signatureAdjoint n (if d = d then n - 1 else n) (x.matrices d) = _
  have hs : signatureAdjoint n (n - 1) (z • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      star z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.smul_one_eq_diagonal, signatureAdjoint_diagonal, Matrix.smul_one_eq_diagonal]
  rw [ite_eq_left rfl, hz, hs, sub_smul]

/-- The real-form elements with scalar distinguished matrix span the corresponding complex
subspace. -/
theorem harrisScalarLieAtDistinguished_span :
    Submodule.span ℂ {x : HarrisLieAlgebra n I |
      x ∈ harrisScalarLieAtDistinguished n I d ∧ x ∈ harrisRealForm n I d} =
      harrisScalarLieAtDistinguished n I d := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
  intro x hx
  let s := harrisLieConjugation n I d
  let J := harrisScalarLieAtDistinguished n I d
  have hinv : s (s x) = x := harrisLieConjugation_involutive x
  have hcx : s x ∈ J := harrisLieConjugation_mem_scalarLie hx
  have h₁ : x + s x ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (x + s x) = _
    rw [map_add, hinv, add_comm]
  have h₂ : Complex.I • (x - s x) ∈ harrisRealForm n I d := by
    rw [harrisRealForm_iff_conjugation_eq]
    change s (Complex.I • (x - s x)) = _
    rw [map_smulₛₗ, map_sub, hinv, show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  have he : x = (1 / 2 : ℂ) • (x + s x) + (-Complex.I / 2) • (Complex.I • (x - s x)) := by
    rw [smul_smul, div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg, smul_add, smul_sub]
    module
  rw [he]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨J.add_mem hx hcx, h₁⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨J.smul_mem _ (J.sub_mem hx hcx), h₂⟩))

private def harrisScalarExpCurve (x : HarrisLieAlgebra n I)
    (hx : x ∈ harrisScalarLieAtDistinguished n I d) (hr : x ∈ harrisRealForm n I d) (t : ℝ) :
    harrisScalarAtDistinguished n I d := by
  let g := harrisExpCurve x hr t
  let z : ℂ := Classical.choose hx
  have hz : x.matrices d = z • (1 : Matrix (Fin n) (Fin n) ℂ) := Classical.choose_spec hx
  have he : (harrisMatrixAt d g : Matrix (Fin n) (Fin n) ℂ) =
      exp (t • z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [harrisMatrixAt_coe, harrisExpCurve_matrices, hz, ← smul_assoc,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact (NormedSpace.map_exp (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ))
      (continuous_algebraMap _ _) (t • z)).symm
  let gK : harrisKInfinity n I d := ⟨g, mem_harrisKInfinity_of_commute d (by
    change (harrisMatrixAt d g : Matrix (Fin n) (Fin n) ℂ) * _ =
      _ * (harrisMatrixAt d g : Matrix (Fin n) (Fin n) ℂ)
    rw [he, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul])⟩
  exact ⟨gK, mem_harrisScalarAtDistinguished_iff.mpr
    ⟨Units.mk0 (exp (t • z)) (NormedSpace.isUnit_exp _).ne_zero, he⟩⟩

/-- Any subspace stable under the Harris subgroup with scalar distinguished matrix is stable
under the corresponding complex tangent subspace. -/
theorem harrisScalarLie_stable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (harrisKInfinity n I d) V}
    {π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hGK : (harrisPair n I d).IsGKModule ρ π) (S : Submodule ℂ V)
    (hS : ∀ h : harrisScalarAtDistinguished n I d, ∀ v ∈ S, ρ h.val v ∈ S)
    {x : HarrisLieAlgebra n I} (hx : x ∈ harrisScalarLieAtDistinguished n I d) (v : V) (hv : v ∈ S) :
    π x v ∈ S := by
  rw [← harrisScalarLieAtDistinguished_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hys, hyr⟩ := hy
    by_contra hn
    obtain ⟨ℓ, hℓ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    let γ : ℝ → harrisKInfinity n I d := fun t => (harrisScalarExpCurve y hys hyr t).val
    have ht : (harrisPair n I d).IsTangent γ y := isHarrisTangent_harrisExpCurve y hyr
    have hd := hGK.2.2.1 γ y ht v ℓ
    have hf : (fun t => ℓ (ρ (γ t) v)) = fun _ => 0 := by
      funext t
      have hm : ℓ (ρ (γ t) v) ∈ S.map ℓ :=
        Submodule.mem_map_of_mem (hS (harrisScalarExpCurve y hys hyr t) v hv)
      rwa [hmap, Submodule.mem_bot] at hm
    rw [hf] at hd
    exact hℓ (hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  | zero => simp
  | add y z _ _ hy hz =>
    simpa only [map_add, LinearMap.add_apply] using S.add_mem hy hz
  | smul a y _ hy =>
    simpa only [map_smul, LinearMap.smul_apply] using S.smul_mem a hy

end Langlands.Shimura
