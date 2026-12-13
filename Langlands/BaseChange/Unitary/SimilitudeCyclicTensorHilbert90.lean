import Langlands.Algebra.AdelicUnitConjugacyDescentProof
import Langlands.Algebra.TensorNormSplit
import Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.CyclicEtale

/-! # Hilbert 90 for an adelic scalar extension of a cyclic field -/

noncomputable section

open NumberField Langlands.Global
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {k L R : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  {σ : L ≃ₐ[k] L} {l : ℕ}

section Split

variable (S : Type) [CommRing S] [Algebra k S] [Algebra L S] [IsScalarTower k L S]

private def splitCyclicTensor (h : IsCyclicAlgebra σ l) : S ⊗[k] L ≃ₐ[S] (Fin l → S) :=
  (Algebra.TensorProduct.cancelBaseChange k L S S L).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) h.cyclicTensorEquiv).trans
      (Algebra.TensorProduct.piScalarRight L S S (Fin l)))

private theorem splitCyclicTensor_tmul (h : IsCyclicAlgebra σ l) (a : S) (b : L) (i : Fin l) :
    splitCyclicTensor S h (a ⊗ₜ[k] b) i = a * algebraMap L S ((σ ^ i.val) b) := by
  change (1 * (σ ^ i.val) b) • a = _
  rw [one_mul, Algebra.smul_def, mul_comm]

end Split

section Double

local notation "A" => R ⊗[k] L
local notation "τ" => Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) σ

private local instance tensorRight : Algebra L A := Algebra.TensorProduct.rightAlgebra

private def doubleTensorEquiv (h : IsCyclicAlgebra σ l) :
    A ⊗[R] A ≃ₐ[A] (Fin l → A) :=
  (Algebra.TensorProduct.cancelBaseChange k R A A L).trans (splitCyclicTensor A h)

private theorem tensorAut_pow_tmul (m : ℕ) (r : R) (y : L) :
    (τ ^ m) (r ⊗ₜ[k] y) = r ⊗ₜ[k] (σ ^ m) y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ' σ, AlgEquiv.mul_apply, ih]; rfl

private theorem doubleTensorEquiv_tmul (h : IsCyclicAlgebra σ l) (a x : A) (i : Fin l) :
    doubleTensorEquiv h (a ⊗ₜ[R] x) i = a * (τ ^ i.val) x := by
  induction x with
  | tmul r y =>
    simp only [doubleTensorEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
      splitCyclicTensor_tmul, tensorAut_pow_tmul, Algebra.smul_def]
    rw [mul_comm _ a, mul_assoc]
    change a * ((r ⊗ₜ[k] (1 : L)) * ((1 : R) ⊗ₜ[k] _)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hx, hy, mul_add]

variable [FiniteDimensional k L]

/-- The determinant norm on the cyclic tensor algebra is the product over
all powers of the generator, viewed in that algebra. -/
theorem cyclicTensor_norm_eq_prod (h : IsCyclicAlgebra σ l) (x : A) :
    algebraMap R A (Algebra.norm R x) = ∏ i ∈ Finset.range l, (τ ^ i) x := by
  let f := IsScalarTower.toAlgHom k R A
  have hmap : Algebra.TensorProduct.map f (AlgHom.id k L) x =
      Algebra.TensorProduct.cancelBaseChange k R A A L ((1 : A) ⊗ₜ[R] x) := by
    induction x with
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
        Algebra.smul_def, mul_one]
      rfl
    | add a b ha hb => rw [map_add, ha, hb, TensorProduct.tmul_add, map_add]
  change f (Algebra.norm R x) = _
  rw [← CentralSimple.norm_baseChange_naturality (Module.finBasis k L) f x, hmap,
    ← Algebra.norm_eq_of_algEquiv (splitCyclicTensor A h), Langlands.Algebra.norm_pi,
    ← Fin.prod_univ_eq_prod_range (fun i => (τ ^ i) x) l]
  apply Finset.prod_congr rfl
  intro i _
  exact (doubleTensorEquiv_tmul h 1 x i).trans (one_mul _)

private def cyclicNext (i : Fin l) : Fin l :=
  if h : i.val + 1 < l then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

omit [FiniteDimensional k L] in
private theorem cyclicNext_pow (h : IsCyclicAlgebra σ l) (i : Fin l) (b : A) :
    (τ ^ (cyclicNext i).val) b = (τ ^ i.val) (τ b) := by
  rw [← AlgEquiv.mul_apply, ← pow_succ]
  unfold cyclicNext
  split
  · rfl
  · have hi : i.val + 1 = l := by omega
    rw [hi]
    induction b with
    | tmul r y => rw [tensorAut_pow_tmul l, h.pow_eq_one]; rfl
    | add a b ha hb => rw [map_add, ha, hb, map_add]

private def cyclicDefect (ρ : L ≃ₐ[k] L) (x : A) : A →ₗ[R] A :=
  (LinearMap.mulLeft R x).comp (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) ρ).toLinearMap - LinearMap.id

private theorem cyclicDefect_zero (h : IsCyclicAlgebra σ l) (x : Aˣ)
    (hx : Algebra.norm R x.val = 1) :
    ∃ z : A ⊗[R] A, IsUnit z ∧ (cyclicDefect σ x.val).baseChange A z = 0 := by
  let e := doubleTensorEquiv (R := R) h
  let p (n : ℕ) := ∏ j ∈ Finset.range n, Units.map (τ ^ j).toMonoidHom x
  have hp (n : ℕ) : p (n + 1) = p n * Units.map (τ ^ n).toMonoidHom x :=
    Finset.prod_range_succ _ _
  have hpl : p l = 1 := by
    apply Units.ext
    change Units.coeHom A (p l) = 1
    unfold p
    rw [map_prod]
    exact (cyclicTensor_norm_eq_prod h x.val).symm.trans (by rw [hx, map_one])
  have hnext (i : Fin l) : p (cyclicNext i).val = p i.val * Units.map (τ ^ i.val).toMonoidHom x := by
    rw [← hp]
    unfold cyclicNext
    split
    · rfl
    · rw [show i.val + 1 = l by omega, hpl]
      simp [p]
  let z := e.symm (fun i => ((p i.val)⁻¹).val)
  have hz (i : Fin l) : e z i = ((p i.val)⁻¹).val := congrFun (e.apply_symm_apply _) i
  refine ⟨z, IsUnit.map e.symm (Pi.isUnit_iff.mpr fun i => ((p i.val)⁻¹).isUnit), ?_⟩
  have he (w : A ⊗[R] A) (i : Fin l) :
      e ((cyclicDefect σ x.val).baseChange A w) i =
        (τ ^ i.val) x.val * e w (cyclicNext i) - e w i := by
    induction w with
    | tmul a b =>
      rw [LinearMap.baseChange_tmul]
      simp only [e, doubleTensorEquiv_tmul, cyclicDefect, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply, map_sub, map_mul, cyclicNext_pow h]
      ring
    | add a b ha hb =>
      rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, Pi.add_apply, Pi.add_apply]
      ring
  apply e.injective
  ext i
  rw [he, map_zero, Pi.zero_apply, hz, hz, hnext, sub_eq_zero]
  change ((Units.map (τ ^ i.val).toMonoidHom x *
    (p i.val * Units.map (τ ^ i.val).toMonoidHom x)⁻¹ : Aˣ)).val = _
  rw [mul_inv_rev, mul_inv_cancel_left]

end Double

/-- Hilbert 90 for the cyclic tensor algebra over the adèles of a number
field containing the ground field. -/
theorem exists_unit_div_sigma_of_adeleNorm_eq_one {T : Type} [Field T] [NumberField T]
    [Algebra k (Adeles T)] [FiniteDimensional k L]
    (h : IsCyclicAlgebra σ l) (x : (Adeles T ⊗[k] L)ˣ)
    (hx : Algebra.norm (Adeles T) x.val = 1) :
    ∃ y : (Adeles T ⊗[k] L)ˣ, y / Units.map
        (Algebra.TensorProduct.congr (AlgEquiv.refl : Adeles T ≃ₐ[Adeles T] Adeles T) σ).toMonoidHom
        y = x := by
  let S := Adeles T ⊗[k] L
  let D := cyclicDefect σ x.val
  obtain ⟨w, hw, hD⟩ := cyclicDefect_zero h x hx
  have hker : w ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor S S D) := hD
  rw [Module.Flat.ker_lTensor_eq] at hker
  obtain ⟨z, hz⟩ := hker
  change D.ker.subtype.baseChange S z = w at hz
  obtain ⟨y, hy⟩ := exists_unit_in_adelic_submodule D.ker z (hz ▸ hw)
  exact ⟨y, div_eq_iff_eq_mul.mpr (Units.ext (sub_eq_zero.mp hy).symm)⟩

end Langlands.BaseChange.Unitary
