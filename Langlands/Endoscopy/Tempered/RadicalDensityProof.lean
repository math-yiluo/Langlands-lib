import Langlands.Endoscopy.Tempered.RadicalDensityStatement
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Determinants on fixed quotients and relative densities -/

noncomputable section
open scoped NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure
namespace RadicalDensity

variable {F : Type} [Field F] {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  {P : Type} [AddCommGroup P] [Module F P] [FiniteDimensional F P]

private theorem factor (j : P →ₗ[F] U) (hj : Function.Injective j)
    (A : U ≃ₗ[F] U) (S : P ≃ₗ[F] P) (h : ∀ p, j (S p) = A (j p))
    (hm : LinearMap.range j ≤ (LinearMap.range j).comap A.toLinearMap) :
    A.toLinearMap.det = S.toLinearMap.det *
      ((LinearMap.range j).mapQ (LinearMap.range j) A.toLinearMap hm).det := by
  let e := LinearEquiv.ofInjective j hj
  have hr : A.toLinearMap.restrict hm = e.toLinearMap ∘ₗ S.toLinearMap ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro u
    obtain ⟨p,rfl⟩ := e.surjective u
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (h p).symm
  rw [LinearMap.det_eq_det_mul_det _ _ hm, hr, LinearMap.det_conj]

private theorem determinant [TopologicalSpace F] [IsTopologicalRing F]
    {V : Type} [TopologicalSpace V] (j : P →ₗ[F] U) (hj : Function.Injective j)
    (B : V → LinearMap.BilinForm F U) (x : V) (hB : ∀ z, (B z).IsRefl)
    (hp : ∀ z, LinearMap.range j ≤ (B z).ker) (hx : (B x).ker = LinearMap.range j)
    (hc : ∀ a b, Continuous fun z => B z a b) :
    ∃ D : V → F, Continuous D ∧ D x ≠ 0 ∧
      ∀ (A : U ≃ₗ[F] U) (S : P ≃ₗ[F] P), (∀ p, j (S p) = A (j p)) →
      ∀ z t, (∀ a b, B t (A a) (A b) = B z a b) →
      A.toLinearMap.det ^ 2 * D t = S.toLinearMap.det ^ 2 * D z := by
  let K := LinearMap.range j
  have hp' (z : V) : K ≤ (B z).flip.ker := by
    intro a ha
    rw [LinearMap.mem_ker]
    ext b
    exact (hB z).eq_zero (DFunLike.congr_fun (LinearMap.mem_ker.mp (hp z ha)) b)
  let C (z : V) : LinearMap.BilinForm F (U ⧸ K) :=
    LinearMap.liftQ₂ K K (B z) (hp z) (hp' z)
  let b := Module.finBasis F (U ⧸ K)
  refine ⟨fun z => (LinearMap.BilinForm.toMatrix b (C z)).det, ?_, ?_, ?_⟩
  · apply Continuous.matrix_det
    apply continuous_matrix
    intro r s
    simp only [LinearMap.BilinForm.toMatrix_apply]
    obtain ⟨u,hu⟩ := K.mkQ_surjective (b r)
    obtain ⟨v,hv⟩ := K.mkQ_surjective (b s)
    rw [← hu, ← hv]
    exact hc u v
  · apply (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro q hq
    obtain ⟨u,rfl⟩ := K.mkQ_surjective q
    apply (Submodule.Quotient.mk_eq_zero K).mpr
    rw [show K = (B x).ker from hx.symm, LinearMap.mem_ker]
    ext v
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hq) (K.mkQ v)
  · intro A S h z t ht
    have hm : K ≤ K.comap A.toLinearMap := by
      rintro _ ⟨p,rfl⟩
      exact ⟨S p,h p⟩
    let Q := K.mapQ K A.toLinearMap hm
    have he : (C t).comp Q Q = C z := by
      refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
      obtain ⟨a,rfl⟩ := K.mkQ_surjective u
      obtain ⟨c,rfl⟩ := K.mkQ_surjective v
      exact ht a c
    have hd := congrArg (fun L => (LinearMap.BilinForm.toMatrix b L).det) he
    simp only [LinearMap.BilinForm.toMatrix_comp b b, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix] at hd
    dsimp only
    rw [factor j hj A S h hm, ← hd]
    change (S.toLinearMap.det * Q.det) ^ 2 * _ = _
    ring

end RadicalDensity

/-- Apply the determinant calculation to both forms, then take the square
root of the normalized absolute determinant for the varying form. -/
theorem radicalDensity : RadicalDensityStatement := by
  intro F _ _ _ _ U _ _ _ P _ _ _ V _ _ _ _ j i hj hi β B x hβ hv hB hp hx hc
  obtain ⟨D,hD,hDx,hd⟩ := RadicalDensity.determinant j hj B x hB hp hx hc
  obtain ⟨E,_,hEx,he⟩ := RadicalDensity.determinant i hi (fun _ : V => β) x
    (fun _ => hβ) (fun _ => hv.ge) hv (fun _ _ => continuous_const)
  let a := LocalField.residueNormalizedAbsoluteValue F
  let w (z : V) : ℝ≥0 := ⟨Real.sqrt (a (D z)), Real.sqrt_nonneg _⟩
  refine ⟨w, Continuous.subtype_mk (Continuous.sqrt
    ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp hD)) _, ?_, ?_⟩
  · exact NNReal.coe_pos.mp (Real.sqrt_pos.2 (a.pos hDx))
  intro A S T hS hT h₁ h₂ z
  have ha : A.toLinearMap.det ^ 2 = T.toLinearMap.det ^ 2 :=
    mul_right_cancel₀ hEx (he A T hT x x h₁)
  have hb := hd A S hS z (T z) (h₂ z)
  rw [ha, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det] at hb
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mul,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
  change a _ * Real.sqrt (a (D z)) = a _ * Real.sqrt (a (D (T z)))
  apply (sq_eq_sq₀ (mul_nonneg (a.nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (a.nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (a.nonneg _), Real.sq_sqrt (a.nonneg _),
    ← map_pow, ← map_pow, ← map_mul, ← map_mul, hb]

end Langlands.Endoscopy.Tempered
