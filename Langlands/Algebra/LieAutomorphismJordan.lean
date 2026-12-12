import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Multiplicative Jordan decomposition of a Lie automorphism -/

noncomputable section

open Langlands.LinearAlgebra LinearMap Module Polynomial
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [PerfectField k] [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

local notation "R" => End.rTensorAlgHom k L L
local notation "T" => End.lTensorAlgHom k L L

omit [PerfectField k] [FiniteDimensional k L] in
private theorem commute_tensorFactors (x y : End k L) :
    Commute (R x) (T y) := by
  change (x.rTensor L).comp (y.lTensor L) = (y.lTensor L).comp (x.rTensor L)
  rw [rTensor_comp_lTensor, lTensor_comp_rTensor]

omit [PerfectField k] in
private theorem semisimple_of_endAlgHom {V : Type*} [AddCommGroup V] [Module k V]
    (F : End k L →ₐ[k] End k V) {x : End k L} (hx : x.IsSemisimple) :
    (F x).IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hx.minpoly_squarefree
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem jordanSemisimplePart_tensorProduct (A : End k L) :
    jordanSemisimplePart (R A * T A) =
      R (jordanSemisimplePart A) * T (jordanSemisimplePart A) := by
  let N := jordanNilpotentPart A
  let S := jordanSemisimplePart A
  obtain ⟨_, hn, hs, hc⟩ := jordanSemisimplePart_properties A
  have hA : A = N + S := (sub_add_cancel A S).symm
  have hAN : Commute A N := hA.symm ▸ (Commute.refl N).add_left hc.symm
  have hAS : Commute A S := hA.symm ▸ hc.add_left (Commute.refl S)
  let P := R N * T A
  let Q := R S * T N
  have hPQ : Commute P Q :=
    ((hc.map R).mul_right (commute_tensorFactors _ _)).mul_left
      ((commute_tensorFactors _ _).symm.mul_right (hAN.map T))
  have hP : IsNilpotent P := (commute_tensorFactors _ _).isNilpotent_mul_right (hn.map R)
  have hQ : IsNilpotent Q := (commute_tensorFactors _ _).isNilpotent_mul_left (hn.map T)
  have hPS : Commute P (R S * T S) :=
    ((hc.map R).mul_right (commute_tensorFactors _ _)).mul_left
      ((commute_tensorFactors _ _).symm.mul_right (hAS.map T))
  have hQS : Commute Q (R S * T S) :=
    ((Commute.refl (R S)).mul_right (commute_tensorFactors _ _)).mul_left
      ((commute_tensorFactors _ _).symm.mul_right (hc.map T))
  have hsum : R A * T A = (P + Q) + R S * T S := by
    change R A * T A = (R (A - S) * T A + R S * T (A - S)) + R S * T S
    rw [map_sub, map_sub, sub_mul, mul_sub]
    abel
  exact jordanSemisimplePart_eq_of_decomposition _ _ _ (hPQ.isNilpotent_add hP hQ)
    (Module.End.IsSemisimple.mul_of_commute (commute_tensorFactors S S)
      (semisimple_of_endAlgHom R hs) (semisimple_of_endAlgHom T hs))
    (hPS.add_left hQS) hsum

private theorem jordanSemisimplePart_map_lie (f : L ≃ₗ⁅k⁆ L) (x y : L) :
    jordanSemisimplePart f.toLinearEquiv.toLinearMap ⁅x, y⁆ =
      ⁅jordanSemisimplePart f.toLinearEquiv.toLinearMap x,
        jordanSemisimplePart f.toLinearEquiv.toLinearMap y⁆ := by
  let A := f.toLinearEquiv.toLinearMap
  let bracket : L ⊗[k] L →ₗ[k] L := TensorProduct.lift (LieAlgebra.ad k L).toLinearMap
  have h : A.comp bracket = bracket.comp (R A * T A) := by
    apply TensorProduct.ext'
    intro u v
    change f ⁅u, v⁆ = ⁅f u, f v⁆
    exact f.map_lie u v
  have hS := jordanSemisimplePart_intertwines bracket h
  rw [jordanSemisimplePart_tensorProduct] at hS
  exact LinearMap.congr_fun hS (x ⊗ₜ[k] y)

omit [PerfectField k] [FiniteDimensional k L] in
private def linearEquivUnit (e : L ≃ₗ[k] L) : (End k L)ˣ where
  val := e.toLinearMap
  inv := e.symm.toLinearMap
  val_inv := LinearMap.ext e.apply_symm_apply
  inv_val := LinearMap.ext e.symm_apply_apply

private theorem isUnit_jordanSemisimplePart (e : L ≃ₗ[k] L) :
    IsUnit (jordanSemisimplePart e.toLinearMap) := by
  let A := e.toLinearMap
  let N := jordanNilpotentPart A
  let S := jordanSemisimplePart A
  let u := linearEquivUnit e
  obtain ⟨_, hn, _, hc⟩ := jordanSemisimplePart_properties A
  have hA : A = N + S := (sub_add_cancel A S).symm
  have hAN : Commute A N := hA.symm ▸ (Commute.refl N).add_left hc.symm
  have hInv : Commute (↑u⁻¹ : End k L) N := Commute.units_inv_left (show Commute (↑u) N from hAN)
  have hnil := hInv.isNilpotent_mul_left hn
  have hprod : A * (↑u⁻¹ : End k L) = 1 := u.val_inv
  have hS : A * (1 - (↑u⁻¹ : End k L) * N) = S := by
    rw [mul_sub, mul_one, ← mul_assoc, hprod, one_mul]
    exact sub_sub_cancel A S
  change IsUnit S
  rw [← hS]
  exact u.isUnit.mul hnil.isUnit_one_sub

/-- The semisimple additive Jordan part of a Lie automorphism is a Lie
automorphism. -/
def semisimpleLieAutomorphism (f : L ≃ₗ⁅k⁆ L) : L ≃ₗ⁅k⁆ L :=
  LieEquiv.ofBijective ⟨jordanSemisimplePart f.toLinearEquiv.toLinearMap,
    fun {x y} => jordanSemisimplePart_map_lie f x y⟩
    ((Module.End.isUnit_iff _).1 (isUnit_jordanSemisimplePart f.toLinearEquiv))

@[simp]
theorem semisimpleLieAutomorphism_toLinearMap (f : L ≃ₗ⁅k⁆ L) :
    (semisimpleLieAutomorphism f).toLinearEquiv.toLinearMap =
      jordanSemisimplePart f.toLinearEquiv.toLinearMap := rfl

/-- The multiplicative unipotent factor, obtained by composing with the
inverse of the semisimple factor. -/
def unipotentLieAutomorphism (f : L ≃ₗ⁅k⁆ L) : L ≃ₗ⁅k⁆ L :=
  f.trans (semisimpleLieAutomorphism f).symm

theorem semisimpleLieAutomorphism_mul_unipotentLieAutomorphism (f : L ≃ₗ⁅k⁆ L) :
    (semisimpleLieAutomorphism f).toLinearEquiv.toLinearMap *
      (unipotentLieAutomorphism f).toLinearEquiv.toLinearMap = f.toLinearEquiv.toLinearMap :=
  LinearMap.ext fun x => (semisimpleLieAutomorphism f).apply_symm_apply (f x)

private theorem unipotentLieAutomorphism_sub_one_eq (f : L ≃ₗ⁅k⁆ L) :
    (unipotentLieAutomorphism f).toLinearEquiv.toLinearMap - 1 =
      (semisimpleLieAutomorphism f).symm.toLinearEquiv.toLinearMap *
        jordanNilpotentPart f.toLinearEquiv.toLinearMap := by
  let e := (semisimpleLieAutomorphism f).toLinearEquiv
  change e.symm.toLinearMap * f.toLinearEquiv.toLinearMap - 1 =
    e.symm.toLinearMap * (f.toLinearEquiv.toLinearMap - e.toLinearMap)
  rw [mul_sub, show e.symm.toLinearMap * e.toLinearMap = 1 from (linearEquivUnit e).inv_val]

theorem isNilpotent_unipotentLieAutomorphism_sub_one (f : L ≃ₗ⁅k⁆ L) :
    IsNilpotent ((unipotentLieAutomorphism f).toLinearEquiv.toLinearMap - 1) := by
  let A := f.toLinearEquiv.toLinearMap
  let e := (semisimpleLieAutomorphism f).toLinearEquiv
  obtain ⟨_, hN, _, hc⟩ := jordanSemisimplePart_properties A
  have h := Commute.units_inv_left
    (show Commute (↑(linearEquivUnit e)) (jordanNilpotentPart A) from hc.symm)
  rw [unipotentLieAutomorphism_sub_one_eq]
  exact h.isNilpotent_mul_left hN

theorem commute_unipotentLieAutomorphism (f : L ≃ₗ⁅k⁆ L) :
    Commute f.toLinearEquiv.toLinearMap (unipotentLieAutomorphism f).toLinearEquiv.toLinearMap := by
  let A := f.toLinearEquiv.toLinearMap
  let N := jordanNilpotentPart A
  let e := (semisimpleLieAutomorphism f).toLinearEquiv
  let u := linearEquivUnit e
  obtain ⟨_, _, _, hc⟩ := jordanSemisimplePart_properties A
  have hA : A = N + (↑u : End k L) := (sub_add_cancel A e.toLinearMap).symm
  have h : Commute A (↑u : End k L) := hA.symm ▸ hc.add_left (Commute.refl (↑u : End k L))
  exact (Commute.units_inv_right h).mul_right (Commute.refl A)

end Langlands.Algebra
