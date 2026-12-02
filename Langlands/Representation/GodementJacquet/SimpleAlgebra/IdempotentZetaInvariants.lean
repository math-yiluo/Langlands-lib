import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentSplitChart
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaCoordinates
import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Algebra.ReducedNormRegular
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Trace.Basic

/-! # Reduced norms, reduced traces and Jacobians in idempotent parabolic coordinates -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Automorphic.DivisionHeckeClass Langlands.Brauer Langlands.CentralSimple
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open scoped TensorProduct

universe u

section RegularRepresentation

variable (F : Type u) [Field F] {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]

/-- The specialization of the reduced norm to elements of the original algebra. -/
def reducedNormOf [Algebra.IsCentral F B] [IsSimpleRing B] : B →* F :=
  (reducedNorm F B F).toMonoidHom.comp
    (Algebra.TensorProduct.includeRight : B →ₐ[F] F ⊗[F] B).toMonoidHom

/-- The determinant of the left regular representation is the reduced-degree power of
reduced norm. -/
theorem det_mulLeft_eq_reducedNormOf_pow [Algebra.IsCentral F B] [IsSimpleRing B] (x : B) :
    LinearMap.det (LinearMap.mulLeft F x) = reducedNormOf F x ^ reducedDegree F B := by
  change Algebra.norm F x = _
  rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid F B).symm,
    Algebra.TensorProduct.lid_symm_apply, norm_eq_reducedNorm_pow]
  rfl

variable {L : Type*} [Field L] [Algebra F L] {I : Type*} [Fintype I] [DecidableEq I]

private theorem reducedNormOf_map_chart [Algebra.IsCentral F B] [IsSimpleRing B]
    (E : L ⊗[F] B ≃ₐ[L] Matrix I I L) (hI : Fintype.card I = reducedDegree F B) (x : B) :
    algebraMap F L (reducedNormOf F x) = (E (1 ⊗ₜ[F] x)).det := by
  classical
  let E' := E.trans (Matrix.reindexAlgEquiv L L ((Fintype.equivFin I).trans (finCongr hI)))
  have h := reducedNorm_naturality F B (Algebra.ofId F L) (1 ⊗ₜ[F] x)
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
  change reducedNorm F B L (1 ⊗ₜ[F] x) = algebraMap F L (reducedNormOf F x) at h
  rw [← h, reducedNorm_eq_chart_det F B E']
  exact Matrix.det_reindexAlgEquiv L L ((Fintype.equivFin I).trans (finCongr hI))
    (E (1 ⊗ₜ[F] x))

private theorem trace_columnMaps (A : Matrix I I L) :
    LinearMap.trace L (I → I → L)
      (LinearMap.pi fun i : I => (Matrix.toLin' A).comp (LinearMap.proj i)) =
      (Fintype.card I : L) * A.trace := by
  classical
  let b := Pi.basisFun L I
  let B := Pi.basis (fun _ : I => b)
  let T := LinearMap.pi (fun i : I => (Matrix.toLin' A).comp (LinearMap.proj i))
  have h (i j : I) : LinearMap.toMatrix B B T ⟨i, j⟩ ⟨i, j⟩ = A j j := by
    rw [LinearMap.toMatrix_apply' B B]
    simp [B, b, T, Pi.basis_apply, Pi.basis_repr, Matrix.toLin'_apply]
  change LinearMap.trace L (I → I → L) T = (Fintype.card I : L) * A.trace
  rw [LinearMap.trace_eq_matrix_trace L B, Matrix.trace, Fintype.sum_sigma]
  simp only [Matrix.diag_apply, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.trace]

private theorem trace_regular_matrix (A : Matrix I I L) :
    LinearMap.trace L (Matrix I I L) (Algebra.lmul L (Matrix I I L) A) =
      (Fintype.card I : L) * A.trace := by
  let e := (Matrix.transposeLinearEquiv I I L L).trans (Matrix.ofLinearEquiv L).symm
  have h : e.conj (Algebra.lmul L (Matrix I I L) A) =
      LinearMap.pi (fun i : I => (Matrix.toLin' A).comp (LinearMap.proj i)) := by
    ext x i j
    simp [e, LinearEquiv.conj_apply, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.toLin'_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      mul_comm]
  rw [← LinearMap.trace_conj' _ e, h, trace_columnMaps]

private theorem reducedTraceOf_map_chart [CharZero F] {n : ℕ} (hn : 0 < n)
    (E : L ⊗[F] B ≃ₐ[L] Matrix I I L) (hI : Fintype.card I = n) (x : B) :
    algebraMap F L (reducedTraceOf (F := F) n x) = (E (1 ⊗ₜ[F] x)).trace := by
  let y := (1 : L) ⊗ₜ[F] x
  have hc : E.toLinearEquiv.conj (Algebra.lmul L (L ⊗[F] B) y) =
      Algebra.lmul L (Matrix I I L) (E y) := by
    refine LinearMap.ext fun m => ?_
    change E (y * E.symm m) = E y * m
    rw [map_mul, E.apply_symm_apply]
  have ht := LinearMap.trace_conj' (Algebra.lmul L (L ⊗[F] B) y) E.toLinearEquiv
  rw [hc, trace_regular_matrix, hI] at ht
  dsimp only [y] at ht
  rw [← Algebra.baseChange_lmul, LinearMap.trace_baseChange] at ht
  have hnF : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  have hnL : (n : L) ≠ 0 := by
    intro h
    apply hnF
    apply (algebraMap F L).injective
    simpa only [map_natCast, map_zero] using h
  change _ = algebraMap F L (LinearMap.trace F B (LinearMap.mulLeft F x)) at ht
  rw [reducedTraceOf, map_mul, map_inv₀, map_natCast, ← ht, ← mul_assoc, inv_mul_cancel₀ hnL,
    one_mul]

end RegularRepresentation

section DiagonalInvariants

variable (F : Type u) [Field F] {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable {e : B} (he : IsIdempotentElem e)

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

omit [FiniteDimensional F B] in
private theorem chart_block_sum {L : Type*} [Field L] [Algebra F L] {r t : ℕ}
    (C : IdempotentSplitChart F L he r t) (a : he.Corner) (d : he.one_sub.Corner) (z : Upper) :
    C.ambient (1 ⊗ₜ[F] (a.val + d.val + z.val)) =
      Matrix.fromBlocks (C.first (1 ⊗ₜ[F] a)) (C.upper (1 ⊗ₜ[F] z)) 0
        (C.second (1 ⊗ₜ[F] d)) := by
  have h₁ := C.first_eq (1 ⊗ₜ[F] a)
  have h₂ := C.second_eq (1 ⊗ₜ[F] d)
  have hU := C.upper_eq (1 ⊗ₜ[F] z)
  simp only [LinearMap.baseChange_tmul, cornerInclusion_apply, Submodule.subtype_apply] at h₁ h₂ hU
  rw [TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, h₁, h₂, hU,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [add_zero, zero_add]

variable [Algebra.IsCentral F B] [IsSimpleRing B]
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

/-- Reduced norm multiplies across the diagonal blocks of an upper triangular element. -/
theorem reducedNormOf_block_sum (a : he.Corner) (d : he.one_sub.Corner) (z : Upper) :
    reducedNormOf F (a.val + d.val + z.val) = reducedNormOf F a * reducedNormOf F d := by
  classical
  let L := AlgebraicClosure F
  let C := idempotentSplitChart F L he
  have hI : Fintype.card (Fin (reducedDegree F he.Corner) ⊕ Fin (reducedDegree F he.one_sub.Corner)) =
      reducedDegree F B := by simp [C.reducedDegree_eq]
  apply (algebraMap F L).injective
  rw [map_mul, reducedNormOf_map_chart F C.ambient hI, chart_block_sum,
    reducedNormOf_map_chart F C.first (Fintype.card_fin _),
    reducedNormOf_map_chart F C.second (Fintype.card_fin _), Matrix.det_fromBlocks_zero₂₁]

omit [Algebra.IsCentral F he.Corner] [Algebra.IsCentral F he.one_sub.Corner] in
/-- The normalized regular trace adds across the diagonal blocks of an upper triangular element. -/
theorem reducedTraceOf_block_sum [CharZero F] (a : he.Corner) (d : he.one_sub.Corner) (z : Upper) :
    reducedTraceOf (F := F) (reducedDegree F B) (a.val + d.val + z.val) =
      reducedTraceOf (F := F) (reducedDegree F he.Corner) a +
        reducedTraceOf (F := F) (reducedDegree F he.one_sub.Corner) d := by
  classical
  let L := AlgebraicClosure F
  let C := idempotentSplitChart F L he
  have hI : Fintype.card (Fin (reducedDegree F he.Corner) ⊕ Fin (reducedDegree F he.one_sub.Corner)) =
      reducedDegree F B := by simp [C.reducedDegree_eq]
  apply (algebraMap F L).injective
  rw [map_add, reducedTraceOf_map_chart F (reducedDegree_pos F B) C.ambient hI, chart_block_sum,
    reducedTraceOf_map_chart F (reducedDegree_pos F he.Corner) C.first (Fintype.card_fin _),
    reducedTraceOf_map_chart F (reducedDegree_pos F he.one_sub.Corner) C.second (Fintype.card_fin _)]
  simp [Matrix.trace, Fintype.sum_sum_type]

end DiagonalInvariants

section UpperMultiplication

variable (F : Type u) [Field F] {B : Type u} [Ring B] [Algebra F B] {e : B}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

/-- Left and right multiplication by Levi elements preserve the upper corner. -/
def upperCornerMul (a d : Levi) : Upper →ₗ[F] Upper :=
  ((LinearMap.mulRight F d.val).comp
    ((LinearMap.mulLeft F a.val).comp (offDiagonalCorner F e).subtype)).codRestrict Upper (fun z => by
      obtain ⟨x, hx⟩ := z.property
      refine ⟨a.val * x * d.val, ?_⟩
      have ha := (mem_centralizer_singleton_iff F).mp a.property
      have hd := (mem_centralizer_singleton_iff F).mp d.property
      have hdc : d.val * (1 - e) = (1 - e) * d.val := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hd]
      change e * (a.val * x * d.val) * (1 - e) = a.val * z.val * d.val
      rw [← hx, cornerProjection_apply]
      calc
        _ = (e * a.val) * x * (d.val * (1 - e)) := by noncomm_ring
        _ = (a.val * e) * x * ((1 - e) * d.val) := by rw [ha, hdc]
        _ = _ := by noncomm_ring)

@[simp] theorem upperCornerMul_apply_val (a d : Levi) (z : Upper) :
    (upperCornerMul F a d z).val = a.val * z.val * d.val := rfl

/-- Left and right multiplication by Levi units give an automorphism of the upper corner. -/
def upperCornerMulEquiv (a d : Leviˣ) : Upper ≃ₗ[F] Upper :=
  LinearEquiv.ofLinearMap (upperCornerMul F a.val d.val) (upperCornerMul F a.inv d.inv)
    (LinearMap.ext fun z => Subtype.ext (by
      change a.val.val * (a.inv.val * z.val * d.inv.val) * d.val.val = z.val
      rw [← mul_assoc a.val.val (a.inv.val * z.val), ← mul_assoc a.val.val a.inv.val,
        show a.val.val * a.inv.val = 1 from congrArg Subtype.val a.val_inv,
        one_mul, mul_assoc, show d.inv.val * d.val.val = 1 from congrArg Subtype.val d.inv_val,
        mul_one]))
    (LinearMap.ext fun z => Subtype.ext (by
      change a.inv.val * (a.val.val * z.val * d.val.val) * d.inv.val = z.val
      rw [← mul_assoc a.inv.val (a.val.val * z.val), ← mul_assoc a.inv.val a.val.val,
        show a.inv.val * a.val.val = 1 from congrArg Subtype.val a.inv_val,
        one_mul, mul_assoc, show d.val.val * d.inv.val = 1 from congrArg Subtype.val d.val_inv,
        mul_one]))

@[simp] theorem upperCornerMulEquiv_apply_val (a d : Leviˣ) (z : Upper) :
    (upperCornerMulEquiv F a d z).val = a.val.val * z.val * d.val.val := rfl

private theorem chart_diagonal {L : Type*} [Field L] [Algebra F L] {he : IsIdempotentElem e}
    {r t : ℕ} (C : IdempotentSplitChart F L he r t) (m : Levi) :
    C.ambient (1 ⊗ₜ[F] m.val) =
      Matrix.fromBlocks (C.first (1 ⊗ₜ[F] ((diagonalCornerEquiv F he).symm m).1)) 0 0
        (C.second (1 ⊗ₜ[F] ((diagonalCornerEquiv F he).symm m).2)) := by
  let x := (diagonalCornerEquiv F he).symm m
  have hm : x.1.val + x.2.val = m.val := congrArg Subtype.val
    ((diagonalCornerEquiv F he).apply_symm_apply m)
  simpa only [Submodule.coe_zero, add_zero, hm, TensorProduct.tmul_zero, map_zero] using
    chart_block_sum F he C x.1 x.2 (0 : Upper)

private theorem upperCornerMul_baseChange {L : Type*} [Field L] [Algebra F L]
    (a d : Levi) (z : L ⊗[F] Upper) :
    (offDiagonalCorner F e).subtype.baseChange L ((upperCornerMul F a d).baseChange L z) =
      (1 ⊗ₜ[F] a.val) * ((offDiagonalCorner F e).subtype.baseChange L z) * (1 ⊗ₜ[F] d.val) := by
  induction z using TensorProduct.inductionOn with
  | tmul t z =>
    simp [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add z w hz hw => simp only [map_add, hz, hw, mul_add, add_mul]

variable [FiniteDimensional F B] [Algebra.IsCentral F B] [IsSimpleRing B] (he : IsIdempotentElem e)
variable [Algebra.IsCentral F he.Corner] [IsSimpleRing he.Corner]
variable [Algebra.IsCentral F he.one_sub.Corner] [IsSimpleRing he.one_sub.Corner]

/-- The determinant of the upper-corner map `z ↦ a z d` is the product of the two diagonal
reduced norms with exponents equal to the opposite block sizes. -/
theorem det_upperCornerMul (a d : Levi) :
    LinearMap.det (upperCornerMul F a d) =
      reducedNormOf F ((diagonalCornerEquiv F he).symm a).1 ^ reducedDegree F he.one_sub.Corner *
        reducedNormOf F ((diagonalCornerEquiv F he).symm d).2 ^ reducedDegree F he.Corner := by
  classical
  let L := AlgebraicClosure F
  let C := idempotentSplitChart F L he
  let a₁ := ((diagonalCornerEquiv F he).symm a).1
  let d₂ := ((diagonalCornerEquiv F he).symm d).2
  let A := C.first (1 ⊗ₜ[F] a₁)
  let D := C.second (1 ⊗ₜ[F] d₂)
  let M := (upperCornerMul F a d).baseChange L
  let Q := C.upper.conj M
  have hQ (z : Matrix (Fin (reducedDegree F he.Corner)) (Fin (reducedDegree F he.one_sub.Corner)) L) :
      Q z = A * z * D := by
    let y := C.upper.symm z
    have hz : C.upper y = z := C.upper.apply_symm_apply z
    have h := C.upper_eq (M y)
    change _ = Matrix.fromBlocks 0 (Q z) 0 0 at h
    rw [show M y = (upperCornerMul F a d).baseChange L y from rfl, upperCornerMul_baseChange,
      map_mul, map_mul, chart_diagonal, chart_diagonal, C.upper_eq y, hz,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at h
    simpa only [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      add_zero] using (congrArg Matrix.toBlocks₁₂ h).symm
  apply (algebraMap F L).injective
  change _ = algebraMap F L (reducedNormOf F a₁ ^ reducedDegree F he.one_sub.Corner *
    reducedNormOf F d₂ ^ reducedDegree F he.Corner)
  rw [map_mul, map_pow, map_pow, reducedNormOf_map_chart F C.first (Fintype.card_fin _),
    reducedNormOf_map_chart F C.second (Fintype.card_fin _), ← LinearMap.det_baseChange,
    ← LinearMap.det_conj _ C.upper]
  change LinearMap.det Q =
    A.det ^ reducedDegree F he.one_sub.Corner * D.det ^ reducedDegree F he.Corner
  simpa only [Algebra.norm_self, MonoidHom.id_apply, Fintype.card_fin] using
    Langlands.HarmonicAnalysis.det_restrictScalars_mul_mul (F := L) A D Q hQ

end UpperMultiplication

end Langlands.GodementJacquet.SimpleAlgebra
