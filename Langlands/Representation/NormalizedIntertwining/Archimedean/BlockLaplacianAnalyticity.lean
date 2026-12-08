import Langlands.Analysis.VectorFieldWordAnalyticity
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockUniformGrowth

/-! # Analyticity for the block Laplacian -/

noncomputable section

open Set
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear BlockUniformGrowth

variable {F : Type} [RCLike F] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) F
local notation "G" => Langlands.GeneralLinear n F
local notation "S" => Set.ofPred (fun A : M => IsUnit A)
local notation "J" => Fin (frameCard n)

set_option maxHeartbeats 600000 in
/-- In the invertible matrix chart, a smooth function killed by a monic polynomial in the
block frame sum of squares is real analytic. The equation is given in terms of right words. -/
theorem analyticOnNhd_unitsExtension_of_blockWords {f : G → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
    {p : Polynomial ℂ} (hp : p.Monic)
    (hzero : ∀ g : G, ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j * ∑ i : Fin j → J,
        iteratedRightDerivative F ((squareWord i).map frameDir) f g = 0) :
    AnalyticOnNhd ℝ (unitsExtension f) S := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ M))
  let e : M ≃L[ℝ] E :=
    (Module.finBasis ℝ M).equivFunL.trans (EuclideanSpace.equiv _ ℝ).symm
  let T : Set E := e.symm ⁻¹' S
  let L (i : J) : E →L[ℝ] E :=
    e.toContinuousLinearMap.comp
      (((ContinuousLinearMap.mul ℝ M).flip (frameDir i)).comp e.symm.toContinuousLinearMap)
  let H (w : List J) (x : E) :=
    unitsExtension (iteratedRightDerivative F (w.map frameDir) f) (e.symm x)
  have hT : IsOpen T := isOpen_setOf_isUnit_matrix.preimage e.symm.continuous
  have hspan (x : E) (hx : x ∈ T) (ξ : E →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
      ∃ i : J, ξ (L i x) ≠ 0 := by
    change IsUnit (e.symm x) at hx
    obtain ⟨g, hg⟩ := hx
    by_contra! h
    apply hξ
    ext y
    let z : M := (↑(g⁻¹) : M) * e.symm y
    let A : M →L[ℝ] E := e.toContinuousLinearMap.comp (ContinuousLinearMap.mul ℝ M (g : M))
    have hAz : A z = y := by
      change e ((g : M) * ((↑(g⁻¹) : M) * e.symm y)) = y
      have hgg : (g : M) * (↑(g⁻¹) : M) = 1 := g.val_inv
      rw [← mul_assoc, hgg, one_mul, e.apply_symm_apply]
    have hA (i : J) : A (frameDir i) = L i x := by
      change e ((g : M) * frameDir i) = e (e.symm x * frameDir i)
      rw [hg]
    change ξ y = 0
    rw [← hAz, ← sum_traceForm_frameDir_smul z, map_sum, map_sum]
    simp only [map_smul, hA, h, smul_zero, Finset.sum_const_zero]
  have hH (w : List J) (x : E) (hx : x ∈ T) :
      ∀ i : J, H (i :: w) x = fderiv ℝ (H w) x (L i x) := by
    intro i
    let u := iteratedRightDerivative F (w.map frameDir) f
    have hu := contMDiff_iteratedRightDerivative hf (w.map frameDir)
    change IsUnit (e.symm x) at hx
    obtain ⟨g, hg⟩ := hx
    have hdu := differentiableAt_unitsExtension hu (Units.isUnit g)
    have hcomp := (show DifferentiableAt ℝ (unitsExtension u) (e.symm x) by
      rw [← hg]
      exact hdu).hasFDerivAt.comp x e.symm.hasFDerivAt
    have hder : fderiv ℝ (unitsExtension u ∘ e.symm) x =
        (fderiv ℝ (unitsExtension u) (e.symm x)).comp e.symm.toContinuousLinearMap :=
      hcomp.fderiv
    have hL : e.symm.toContinuousLinearMap (L i x) = (g : M) * frameDir i := by
      simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', e.symm_apply_apply, hg]
    change unitsExtension (rightDerivative (matrixModel F n) (frameDir i) u) (e.symm x) =
      fderiv ℝ (unitsExtension u ∘ e.symm) x (L i x)
    rw [hder, ContinuousLinearMap.comp_apply, hL, ← hg, unitsExtension_val,
      rightDerivative_eq_fderiv hu]
  have hAnalytic : AnalyticOnNhd ℝ (H []) T :=
    analyticOnNhd_of_squareSum_polynomial (V := fun i x => L i x) hT
      (fun i x _ => (L i).analyticAt x) hspan H
      ((contDiffOn_unitsExtension hf).comp e.symm.contDiff.contDiffOn fun _ hx => hx)
      (fun i w x hx => hH w x hx i) p.natDegree p.coeff
      (by rw [hp.coeff_natDegree]; exact one_ne_zero) (by
        intro x hx
        change IsUnit (e.symm x) at hx
        obtain ⟨g, hg⟩ := hx
        simpa [H, ← hg, unitsExtension_val] using hzero g)
  intro A hA
  have heA : e A ∈ T := by simpa [T] using hA
  have heq : H [] ∘ e = unitsExtension f := by
    funext Y
    change unitsExtension f (e.symm (e Y)) = unitsExtension f Y
    rw [e.symm_apply_apply]
  exact heq ▸ (hAnalytic (e A) heA).comp (e.analyticAt A)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A smooth function model of a right derivative action carries vectors killed by a monic
block Laplacian polynomial to analytic functions in the invertible matrix chart. -/
theorem analyticOnNhd_unitsExtension_of_blockLaplacian
    (D : M → Module.End ℂ V) (E : V →ₗ[ℂ] (G → ℂ))
    (hs : ∀ v, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ (E v))
    (hD : ∀ X v, E (D X v) = rightDerivative (matrixModel F n) X (E v))
    {v : V} {p : Polynomial ℂ} (hp : p.Monic)
    (hz : Polynomial.aeval (∑ i : J, D (frameDir i) ^ 2) p v = 0) :
    AnalyticOnNhd ℝ (unitsExtension (E v)) S := by
  apply analyticOnNhd_unitsExtension_of_blockWords (hs v) hp
  intro g
  let B (i : J) := D (frameDir i)
  let ℓ : V →ₗ[ℂ] ℂ := (LinearMap.proj g).comp E
  have hw (w : List J) :
      iteratedRightDerivative F (w.map frameDir) (E v) g = ℓ ((w.map B).prod v) := by
    have h (w' : List J) :
        iteratedRightDerivative F (w'.map frameDir) (E v) = E ((w'.map B).prod v) := by
      induction w' with
      | nil => rfl
      | cons i w' ih =>
        simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, B]
        change rightDerivative (matrixModel F n) (frameDir i)
          (iteratedRightDerivative F (w'.map frameDir) (E v)) = _
        rw [ih, hD]
    exact congrFun (h w) g
  simp only [hw]
  rw [Polynomial.aeval_eq_sum_range] at hz
  calc
    _ = ℓ ((∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (∑ i : J, B i ^ 2) ^ j) v) := by
      simp only [pow_two, sum_mul_self_pow_eq_sum_squareWord, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    _ = 0 := by rw [show (∑ i : J, B i ^ 2) = ∑ i : J, D (frameDir i) ^ 2 from rfl, hz, map_zero]

end Langlands.NormalizedIntertwining.Archimedean
