import Langlands.Endoscopy.LieGlobal.Poisson

/-! # Poisson summation on the conjugates of the rational Lie algebra -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic GroupScheme
open Langlands.Automorphic.CuspidalWhittaker

universe u

variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {n : ℕ} (c : Lie.FiniteCoordinates G n)

/-- The conjugate of a rational vector in the adelic row coordinates. -/
theorem lieRow_adjoint (g : AdelicGroupPoints k G) (x : Additive (lieKernel G k)) :
    lieRow c (.of k (Adeles k))
        (adjoint G (Adeles k) g (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) x)) =
      ratRow k n (lieRow c (.of k k) x) * (adjointRowMatrix c g).val := by
  let A := CommAlgCat.of k (Adeles k)
  have hv := c.naturality (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))) x
  change c.equiv A (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) x) =
    (fun i => algebraMap k (Adeles k) (c.equiv (.of k k) x i)) at hv
  apply Matrix.ext
  intro i j
  change c.equiv A (adjoint G A g (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) x)) j =
    (ratRow k n (lieRow c (.of k k) x) *
      ((Lie.adjointRepresentation c).affineMatrix A g).valᵀ) i j
  rw [← Lie.adjointRepresentation_affineAction, MatrixRepresentation.affineAction_apply,
    hv, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private def gramEquiv (B : RationalGL k n) : RatRow k n ≃ RatRow k n where
  toFun v := v * B.val
  invFun v := v * B.inv
  left_inv v := by simp only [Matrix.mul_assoc, B.val_inv, Matrix.mul_one]
  right_inv v := by simp only [Matrix.mul_assoc, B.inv_val, Matrix.mul_one]

private theorem ratRow_gramEquiv (B : RationalGL k n) (v : RatRow k n) :
    ratRow k n (gramEquiv B v) = ratRow k n v * (AdelicGL.rational k n B).val := by
  apply Matrix.ext
  intro i j
  change algebraMap k (Adeles k) ((v * B.val) i j) = _
  simp only [Matrix.mul_apply, map_sum, map_mul, ratRow, Matrix.map_apply,
    AdelicGL.rational_apply]

private theorem absDet_transpose (M : AdelicGL k n) :
    absDet k n (GeneralLinear.inverseTranspose n (Adeles k) M⁻¹) = absDet k n M := by
  have hd : AdelicGL.determinant k n (GeneralLinear.inverseTranspose n (Adeles k) M⁻¹) =
      AdelicGL.determinant k n M := by
    apply Units.ext
    exact Matrix.det_transpose M.val
  rw [absDet, absDet, hd]

private theorem gram_isometry (M : AdelicGL k n) (B : RationalGL k n)
    (h : M.val * (AdelicGL.rational k n B).val * M.valᵀ = (AdelicGL.rational k n B).val) :
    absDet k n M = 1 ∧
    M.val * (AdelicGL.rational k n B).val =
      (AdelicGL.rational k n B).val * (GeneralLinear.inverseTranspose n (Adeles k) M).val := by
  have hG : M * AdelicGL.rational k n B * GeneralLinear.inverseTranspose n (Adeles k) M⁻¹ =
      AdelicGL.rational k n B := Units.ext h
  constructor
  · have he := congrArg (absDet k n) hG
    rw [absDet_mul, absDet_mul, absDet_transpose, absDet_rational, mul_one] at he
    nlinarith [absDet_pos k n M]
  · have he := congrArg (fun L : AdelicGL k n => L *
        GeneralLinear.inverseTranspose n (Adeles k) M) hG
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at he
    exact congrArg Units.val he

/-- Poisson summation for the adelic adjoint translates of a Lie test. -/
theorem adjointPoisson : AdjointPoissonStatement.{u} := by
  intro k _ _ G _ n c B hB ψ hψ f hf g
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  let M := adjointRowMatrix c g
  let e := lieRow c (.of k k)
  let φ : RowVector k n → ℂ := fun z => f ((lieRow c (.of k (Adeles k))).symm z)
  have hφ : φ ∈ schwartzBruhat k n := hf
  obtain ⟨hdet, hcomm⟩ := gram_isometry M B (hB.2 g)
  have hplain (x : Additive (lieKernel G k)) :
      φ (ratRow k n (e x) * M.val) = conjugateValue g f x := by
    unfold φ M e
    rw [← lieRow_adjoint, Equiv.symm_apply_apply]
    rfl
  constructor
  · have hs := summable_periodization k n
      ((schwartzBruhat_properties k n hφ).2.2.comp_mul k n M) 0
    simp only [add_zero] at hs
    exact (e.summable_iff.mpr hs).congr hplain
  · have hp := hasSum_poisson_mul k n ψ hψ hφ M
    simp only [hdet, Complex.ofReal_one, inv_one, one_mul] at hp
    rw [← e.tsum_eq (fun v => φ (ratRow k n v * M.val))] at hp
    simp only [hplain] at hp
    have hq := (e.trans (gramEquiv B)).hasSum_iff.mpr hp
    refine hq.congr_fun fun x => ?_
    simp only [Function.comp_apply, Equiv.trans_apply, ratRow_gramEquiv]
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
    unfold e M
    rw [← lieRow_adjoint]
    rfl

end Langlands.Endoscopy.LieGlobal
