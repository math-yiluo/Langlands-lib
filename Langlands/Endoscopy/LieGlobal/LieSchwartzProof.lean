import Langlands.Endoscopy.LieGlobal.LieSchwartz
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.Fourier
import Langlands.Global.AdeleQuotientCompactProof

/-! # Pulling adelic Schwartz functions back along invertible matrices -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Matrix Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic GroupScheme

universe u

variable {k : Type u} [Field k] [NumberField k] {n m : ℕ}

private theorem map_inverse {R S : Type*} [CommRing R] [CommRing S] (p : R →+* S)
    {M : Matrix (Fin m) (Fin n) R} {N : Matrix (Fin n) (Fin m) R} (h : M * N = 1) :
    M.map p * N.map p = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one p (map_zero p) (map_one p)]

private theorem pure_row_change {M : Matrix (Fin m) (Fin n) (Adeles k)}
    {N : Matrix (Fin n) (Fin m) (Adeles k)} (h : M * N = 1) (h' : N * M = 1)
    {Φ : RowVector k n → ℂ} (hΦ : IsPureSchwartzBruhat k n Φ) :
    IsPureSchwartzBruhat k m (fun x => Φ (x * M)) := by
  let : T2Space (FiniteAdeles k) := t2Space_finiteAdeles k
  let p : Adeles k →+* mixedEmbedding.mixedSpace k :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom.comp
      (RingHom.fst (InfiniteAdeles k) (FiniteAdeles k))
  let q : Adeles k →+* FiniteAdeles k := RingHom.snd (InfiniteAdeles k) (FiniteAdeles k)
  let a := Matrix.toLinearEquivRight'OfInv (map_inverse p h') (map_inverse p h)
  let b := Matrix.toLinearEquivRight'OfInv (map_inverse q h') (map_inverse q h)
  let A := (a.restrictScalars ℝ).toContinuousLinearEquiv
  let B : (Fin m → FiniteAdeles k) ≃ₜ (Fin n → FiniteAdeles k) :=
    { b.toEquiv with
      continuous_toFun := by
        change Continuous (fun x : Fin m → FiniteAdeles k => x ᵥ* M.map q)
        exact continuous_id.matrix_vecMul continuous_const
      continuous_invFun := by
        change Continuous (fun x : Fin n → FiniteAdeles k => x ᵥ* N.map q)
        exact continuous_id.matrix_vecMul continuous_const }
  obtain ⟨F, H, hlc, hc, rfl⟩ := hΦ
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A F, H ∘ B,
    hlc.comp_continuous B.continuous, hc.comp_isClosedEmbedding B.isClosedEmbedding, ?_⟩
  funext x
  have ha : archimedeanCoordinates k n (x * M) = A (archimedeanCoordinates k m x) :=
    funext (RingHom.map_vecMul p M (x 0))
  have hb : finiteCoordinates k n (x * M) = B (finiteCoordinates k m x) :=
    funext (RingHom.map_vecMul q M (x 0))
  change F (archimedeanCoordinates k n (x * M)) * H (finiteCoordinates k n (x * M)) = _
  rw [ha, hb]
  rfl

/-- Invertible changes of row variables preserve the full adelic test space. -/
theorem schwartz_row_change {M : Matrix (Fin m) (Fin n) (Adeles k)}
    {N : Matrix (Fin n) (Fin m) (Adeles k)} (h : M * N = 1) (h' : N * M = 1)
    {Φ : RowVector k n → ℂ} (hΦ : Φ ∈ schwartzBruhat k n) :
    (fun x => Φ (x * M)) ∈ schwartzBruhat k m := by
  induction hΦ using Submodule.span_induction with
  | mem Φ hΦ => exact Submodule.subset_span (pure_row_change h h' hΦ)
  | zero => exact (schwartzBruhat k m).zero_mem
  | add Φ Ψ _ _ hΦ hΨ => exact (schwartzBruhat k m).add_mem hΦ hΨ
  | smul c Φ _ hΦ => exact (schwartzBruhat k m).smul_mem c hΦ

private theorem right_inverse {R : Type*} [CommRing R] (e : (Fin m → R) ≃ₗ[R] (Fin n → R)) :
    e.toLinearMap.toMatrixRight' * e.symm.toLinearMap.toMatrixRight' = 1 := by
  rw [← LinearMap.toMatrixRight'_comp]
  have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => e.symm_apply_apply x
  rw [h, LinearMap.toMatrixRight'_id]

theorem lieSchwartz : LieSchwartzStatement.{u} := by
  intro k _ _ G _ n c f hf
  let A := CommAlgCat.of k (Adeles k)
  constructor
  · intro m d
    let e : (Fin m → Adeles k) ≃ₗ[Adeles k] (Fin n → Adeles k) :=
      (d.equiv A).symm.trans (c.equiv A)
    have h := schwartz_row_change (right_inverse e) (right_inverse e.symm) hf
    have hr (x : RowVector k m) :
        (lieRow c A).symm (x * e.toLinearMap.toMatrixRight') = (lieRow d A).symm x := by
      have he := LinearMap.toMatrixRight'.symm_apply_apply e.toLinearMap
      change (c.equiv A).symm
        (LinearMap.toMatrixRight'.symm e.toLinearMap.toMatrixRight' (x 0)) =
          (d.equiv A).symm (x 0)
      rw [he]
      exact (c.equiv A).symm_apply_apply _
    change (fun x => f ((lieRow c A).symm (x * e.toLinearMap.toMatrixRight'))) ∈
      schwartzBruhat k m at h
    simp_rw [hr] at h
    exact h
  · intro B ψ hψ
    let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
    let M := AdelicGL.rational k n B
    have h := (SchwartzBruhatProof.fourierTransform_mem_and_inversion n ψ hψ hf).1
    have hm : M.val * M⁻¹.val = 1 := M.val_inv
    have hm' : M⁻¹.val * M.val = 1 := M.inv_val
    simpa only [IsLieSchwartz, lieFourier, Equiv.apply_symm_apply] using
      schwartz_row_change hm hm' h

end Langlands.Endoscopy.LieGlobal
