import Langlands.Algebra.ReducedNormRegular
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Descent of conjugacy in a finite-dimensional algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The linear equations for an intertwiner from right multiplication by `y`
to left multiplication by `x`, in the form `x * a - a * y = 0`. -/
def unitIntertwinerMap (x y : A) : A →ₗ[k] A :=
  LinearMap.mulLeft k x - LinearMap.mulRight k y

@[simp] theorem unitIntertwinerMap_apply (x y a : A) :
    unitIntertwinerMap (k := k) x y a = x * a - a * y := rfl

private theorem specialize_intertwiner_combination {J R : Type*} [CommRing R] [Algebra k R]
    (c : J →₀ A) (t : J → R) :
    Algebra.TensorProduct.map (MvPolynomial.aeval (R := k) t) (AlgHom.id k A)
        (∑ i ∈ c.support, MvPolynomial.X i ⊗ₜ[k] c i) =
      ∑ i ∈ c.support, t i ⊗ₜ[k] c i := by
  simp only [map_sum, Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, AlgHom.id_apply]

variable {L : Type*} [Field L] [Algebra k L]

private theorem unitIntertwinerMap_baseChange (x y : A) (z : L ⊗[k] A) :
    (unitIntertwinerMap (k := k) x y).baseChange L z =
      (1 ⊗ₜ[k] x) * z - z * (1 ⊗ₜ[k] y) := by
  induction z using TensorProduct.inductionOn with
  | tmul l a =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
  | add z w hz hw =>
      simp only [map_add, hz, hw, mul_add, add_mul, add_sub_add_comm]

/-- If two elements admit an invertible intertwiner over a field extension,
they admit one over the infinite ground field. -/
theorem exists_unit_intertwiner_of_tensorProduct [Infinite k] [Module.Finite k A]
    {x y : A} (z : (L ⊗[k] A)ˣ)
    (hz : (1 ⊗ₜ[k] x) * (z : L ⊗[k] A) = (z : L ⊗[k] A) * (1 ⊗ₜ[k] y)) :
    ∃ a : Aˣ, x * (a : A) = (a : A) * y := by
  classical
  let b := Module.Free.chooseBasis k L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  let c := e (z : L ⊗[k] A)
  let f := unitIntertwinerMap (k := k) x y
  have hfz : f.baseChange L (z : L ⊗[k] A) = 0 :=
    (unitIntertwinerMap_baseChange x y _).trans (sub_eq_zero.mpr hz)
  have hcomm (i : Module.Free.ChooseBasisIndex k L) (w : L ⊗[k] A) :
      e (f.baseChange L w) i = f (e w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul l a =>
        simp only [e, LinearMap.baseChange_tmul,
          TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
  have hc i : f (c i) = 0 := by
    rw [show f (c i) = e (f.baseChange L (z : L ⊗[k] A)) i from (hcomm i _).symm,
      hfz, map_zero, Finsupp.zero_apply]
  let P := MvPolynomial (Module.Free.ChooseBasisIndex k L) k
  let U : P ⊗[k] A := ∑ i ∈ c.support, MvPolynomial.X i ⊗ₜ[k] c i
  let B := Module.finBasis k A
  let p := Algebra.norm P U
  have hp : p ≠ 0 := by
    intro hp
    have h := CentralSimple.norm_baseChange_naturality B (MvPolynomial.aeval b) U
    dsimp only [U] at h
    rw [specialize_intertwiner_combination c b] at h
    have hsum : ∑ i ∈ c.support, b i ⊗ₜ[k] c i = (z : L ⊗[k] A) := by
      change c.sum (fun i a => b i ⊗ₜ[k] a) = (z : L ⊗[k] A)
      exact (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c).symm.trans
        (e.symm_apply_apply _)
    change Algebra.norm L _ = MvPolynomial.aeval b p at h
    rw [hsum, hp, map_zero] at h
    exact (z.isUnit.map (Algebra.norm L)).ne_zero h
  obtain ⟨t, ht⟩ : ∃ t, MvPolynomial.eval t p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun t => (h t).trans (map_zero _).symm)
  let a := ∑ i ∈ c.support, t i • c i
  have ha : Algebra.norm k a ≠ 0 := by
    have h := CentralSimple.norm_baseChange_naturality B (MvPolynomial.aeval t) U
    dsimp only [U] at h
    rw [specialize_intertwiner_combination c t] at h
    change Algebra.norm k _ = MvPolynomial.aeval t p at h
    have hsum : (Algebra.TensorProduct.lid k A) (∑ i ∈ c.support, t i ⊗ₜ[k] c i) = a := by
      simp [a]
    rw [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid k A), hsum] at h
    exact fun h0 => ht (h.symm.trans h0)
  have haUnit : IsUnit a := (Algebra.lmul_isUnit_iff (R := k)).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha))
  obtain ⟨u, hu⟩ := haUnit
  refine ⟨u, ?_⟩
  rw [hu, ← sub_eq_zero, ← unitIntertwinerMap_apply (k := k)]
  change f a = 0
  simp only [a, map_sum, map_smul, hc, smul_zero, Finset.sum_const_zero]

/-- Conjugacy of units in a finite-dimensional algebra over an infinite field
descends along scalar extension to a field. -/
theorem isConj_of_isConj_tensorProduct [Infinite k] [Module.Finite k A] {x y : Aˣ}
    (h : IsConj
      (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toMonoidHom x)
      (Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A).toMonoidHom y)) :
    IsConj x y := by
  obtain ⟨v, hv⟩ := isConj_iff.mp h.symm
  have hv' := congrArg Units.val ((eq_mul_inv_iff_mul_eq).mp hv.symm)
  obtain ⟨u, hu⟩ := exists_unit_intertwiner_of_tensorProduct v hv'
  exact (isConj_iff.mpr ⟨u, (eq_mul_inv_iff_mul_eq.mpr (Units.ext hu)).symm⟩).symm

end Langlands
