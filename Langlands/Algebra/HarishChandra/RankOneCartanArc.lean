import Langlands.Algebra.HarishChandra.RankOneLieConjugation
import Langlands.Algebra.HarishChandra.RankOneRootCoordinates

/-!
# Formal Cartan conjugation on a rank-one slice
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

open scoped TensorProduct
open PowerSeries

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]
  {C : Data k L ι} {i j : ι}

theorem Data.basis_pow (C : Data k L ι) {l : ι} (hl : l ∈ C.roots) :
    adjointMatrix C.basis (C.basis l) ^ (C.exponent l + 2) = 0 := by
  simpa only [Data.matrix, Data.direction, ite_eq_left hl] using C.matrix_pow l

private theorem innerExp_congr {S M : Type*} [CommRing S] [Algebra ℚ S]
    [LieRing M] [LieAlgebra S M] {x y : M} (h : x = y)
    (hx : IsNilpotent (LieAlgebra.ad S M x)) (hy : IsNilpotent (LieAlgebra.ad S M y)) :
    innerExp x hx = innerExp y hy := by
  subst y
  rfl

namespace RootPair

variable (R : RootPair C i j)
  {A : Type*} [CommRing A] [Algebra k A] [Algebra ℚ A] [CharZero k]

/-- A rank-one slice with a regular Cartan constant term is inner conjugate
to a Cartan arc over the same coefficient ring. The coroot coefficient is
the branch of the square root with the prescribed constant term. -/
theorem exists_cartanArc {V : Type*} [AddCommGroup V] [Module k V]
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0) (v : ι → PowerSeries A)
    (hv : ∀ l ∈ C.roots, l ≠ i → l ≠ j → v l = 0)
    (hs : IsUnit (constantCoeff (R.parameter v)))
    (hb : constantCoeff (v i) = 0) (hc : constantCoeff (v j) = 0) :
    ∃ r : PowerSeries A, r ^ 2 = (R.parameter v) ^ 2 + v i * R.oppositeCoord v ∧
      ∃ E : (PowerSeries A ⊗[k] L) ≃ₗ⁅PowerSeries A⁆ (PowerSeries A ⊗[k] L),
        E (C.vector (R.wallPart v + r • R.corootCoords)) = C.vector v ∧
        (∀ y l, constantCoeff ((C.basis.baseChange (PowerSeries A)).repr (E y) l) =
          constantCoeff ((C.basis.baseChange (PowerSeries A)).repr y l)) ∧
        (∀ y, τ.baseChange (PowerSeries A) (E y) = τ.baseChange (PowerSeries A) y) := by
  let S := PowerSeries A
  let z := C.vector (R.wallPart v)
  let h : S ⊗[k] L := 1 ⊗ₜ[k] R.coroot
  let e : S ⊗[k] L := 1 ⊗ₜ[k] C.basis i
  let f : S ⊗[k] L := algebraMap k S R.scale ⊗ₜ[k] C.basis j
  have hcartan : C.vector (R.corootCoords : ι → S) = h := R.vector_corootCoords
  have hWall : ∀ l ∈ C.roots, R.wallPart v l = 0 := fun _ hl => R.wallPart_apply_root v hl
  have hCoroot : ∀ l ∈ C.roots, (R.corootCoords : ι → S) l = 0 :=
    fun _ hl => R.corootCoords_apply_root hl
  have hhe : ⁅h, e⁆ = (2 : S) • e := by
    change ⁅h, (1 : S) ⊗ₜ[k] C.basis i⁆ = _
    rw [← hcartan, C.lie_cartan_tmul _ hCoroot, R.weightValue_corootCoords, mul_one]
    simp [e, ← TensorProduct.tmul_eq_smul_one_tmul]
  have hhf : ⁅h, f⁆ = -(2 : S) • f := by
    change ⁅h, algebraMap k S R.scale ⊗ₜ[k] C.basis j⁆ = _
    rw [← hcartan, C.lie_cartan_tmul _ hCoroot, R.weightValue_opposite, R.weightValue_corootCoords]
    simp [f, TensorProduct.smul_tmul', smul_eq_mul]
  have hef : ⁅e, f⁆ = h := by
    have hf' : f = (1 : S) ⊗ₜ[k] ((R.scale : k) • C.basis j) := by
      change algebraMap k S R.scale ⊗ₜ[k] C.basis j = _
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [hf']
    change ⁅(1 : S) ⊗ₜ[k] C.basis i, (1 : S) ⊗ₜ[k] ((R.scale : k) • C.basis j)⁆ = h
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, R.bracket]
  have hez : ⁅e, z⁆ = 0 := by
    change ⁅(1 : S) ⊗ₜ[k] C.basis i, C.vector (R.wallPart v)⁆ = 0
    rw [← lie_skew, C.lie_cartan_tmul _ hWall, R.weightValue_wallPart, zero_mul,
      TensorProduct.zero_tmul, neg_zero]
  have hfz : ⁅f, z⁆ = 0 := by
    change ⁅algebraMap k S R.scale ⊗ₜ[k] C.basis j, C.vector (R.wallPart v)⁆ = 0
    rw [← lie_skew, C.lie_cartan_tmul _ hWall, R.weightValue_opposite, R.weightValue_wallPart,
      neg_zero, zero_mul, TensorProduct.zero_tmul, neg_zero]
  have hc' : constantCoeff (R.oppositeCoord v) = 0 := by
    rw [oppositeCoord, map_mul, hc, mul_zero]
  obtain ⟨r, p, q, _, hp, hq, hrs, hr, hri, hrj⟩ :=
    exists_rankOne_arcs (R.parameter v) (v i) (R.oppositeCoord v) hs hb hc'
  let E := innerExp (p ⊗ₜ[k] C.basis i) (isNilpotent_adjoint_tmul C.basis (C.basis_pow R.left_mem) p)
  let F := innerExp ((q * algebraMap k S R.scale) ⊗ₜ[k] C.basis j)
    (isNilpotent_adjoint_tmul C.basis (C.basis_pow R.right_mem) _)
  refine ⟨r, hrs, F.trans E, ?_, ?_, ?_⟩
  · have heArg : p • e = p ⊗ₜ[k] C.basis i := by
      simp [e, ← TensorProduct.tmul_eq_smul_one_tmul]
    have hfArg : q • f = (q * algebraMap k S R.scale) ⊗ₜ[k] C.basis j := by
      simp [f, TensorProduct.smul_tmul', smul_eq_mul]
    have heN : IsNilpotent (LieAlgebra.ad S (S ⊗[k] L) (p • e)) := by
      rw [heArg]
      exact isNilpotent_adjoint_tmul C.basis (C.basis_pow R.left_mem) p
    have hfN : IsNilpotent (LieAlgebra.ad S (S ⊗[k] L) (q • f)) := by
      rw [hfArg]
      exact isNilpotent_adjoint_tmul C.basis (C.basis_pow R.right_mem) _
    have hform := rankOne_innerExp h e f z hhe hhf hef hez hfz r p q heN hfN
    rw [innerExp_congr heArg heN _, innerExp_congr hfArg hfN _, ← hr, ← hri, ← hrj] at hform
    rw [LieEquiv.trans_apply, map_add, map_smul, hcartan]
    exact hform.trans (R.vector_decomp v hv).symm
  · intro y l
    rw [LieEquiv.trans_apply]
    exact (innerExp_tmul_constantCoeff C.basis _ _ (C.basis_pow R.left_mem)
      p hp (F y) l).trans (innerExp_tmul_constantCoeff C.basis _ _ (C.basis_pow R.right_mem)
        _ (by rw [map_mul, hq, zero_mul]) y l)
  · intro y
    rw [LieEquiv.trans_apply]
    exact (innerExp_preserves _ (baseChange_projection_lie τ hτ) _ _ _).trans
      (innerExp_preserves _ (baseChange_projection_lie τ hτ) _ _ _)

end RootPair
end
end Langlands.Algebra.HarishChandra.LieRootChart
