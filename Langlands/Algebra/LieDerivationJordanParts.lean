import Langlands.Algebra.NilpotentAdjointEulerElement
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The additive Jordan parts of a Lie derivation -/

noncomputable section

open Langlands.LinearAlgebra LinearMap Module Polynomial
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type*} [Field k] [PerfectField k] {L : Type*} [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L]

local notation "R" => End.rTensorAlgHom k L L
local notation "S" => End.lTensorAlgHom k L L

omit [PerfectField k] [FiniteDimensional k L] in
private theorem commute_tensorFactors (x y : End k L) :
    Commute (R x) (S y) := by
  change (x.rTensor L).comp (y.lTensor L) = (y.lTensor L).comp (x.rTensor L)
  rw [rTensor_comp_lTensor, lTensor_comp_rTensor]

omit [PerfectField k] in
private theorem semisimple_of_endAlgHom {T : Type*} [AddCommGroup T] [Module k T]
    (F : End k L →ₐ[k] End k T) {x : End k L} (hx : x.IsSemisimple) :
    (F x).IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hx.minpoly_squarefree
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem jordanSemisimplePart_tensorSum (D : End k L) :
    jordanSemisimplePart (R D + S D) =
      R (jordanSemisimplePart D) + S (jordanSemisimplePart D) := by
  let dₙ := jordanNilpotentPart D
  let dₛ := jordanSemisimplePart D
  obtain ⟨_, hn, hs, hc⟩ := jordanSemisimplePart_properties D
  have hs₁ := semisimple_of_endAlgHom R hs
  have hs₂ := semisimple_of_endAlgHom S hs
  have hn' := (commute_tensorFactors dₙ dₙ).isNilpotent_add (hn.map R) (hn.map S)
  have hs' := Module.End.IsSemisimple.add_of_commute (commute_tensorFactors dₛ dₛ) hs₁ hs₂
  have hc' : Commute (R dₙ + S dₙ) (R dₛ + S dₛ) :=
    ((hc.map R).add_right (commute_tensorFactors _ _)).add_left
      ((commute_tensorFactors _ _).symm.add_right (hc.map S))
  have hD : D = dₙ + dₛ := (sub_add_cancel D dₛ).symm
  have hsum : R D + S D = (R dₙ + S dₙ) + (R dₛ + S dₛ) := by
    rw [hD, map_add, map_add]
    abel
  exact jordanSemisimplePart_eq_of_decomposition _ _ _ hn' hs' hc' hsum

/-- The semisimple part of a derivation is itself a derivation. -/
def semisimpleLieDerivation (D : LieDerivation k L L) : LieDerivation k L L := by
  let bracket : L ⊗[k] L →ₗ[k] L := TensorProduct.lift (LieAlgebra.ad k L).toLinearMap
  have hbr (x y : L) : bracket (x ⊗ₜ[k] y) = ⁅x, y⁆ := rfl
  let d := D.toLinearMap
  have h : d.comp bracket = bracket.comp (R d + S d) := by
    apply TensorProduct.ext'
    intro x y
    change D (bracket (x ⊗ₜ[k] y)) =
      bracket ((D x ⊗ₜ[k] y) + (x ⊗ₜ[k] D y))
    rw [map_add, hbr, hbr, hbr, D.apply_lie_eq_add, add_comm]
  have hs := jordanSemisimplePart_intertwines bracket h
  rw [jordanSemisimplePart_tensorSum] at hs
  refine ⟨jordanSemisimplePart d, fun x y ↦ ?_⟩
  have hxy := LinearMap.congr_fun hs (x ⊗ₜ[k] y)
  change jordanSemisimplePart d (bracket (x ⊗ₜ[k] y)) =
    bracket (jordanSemisimplePart d x ⊗ₜ[k] y + x ⊗ₜ[k] jordanSemisimplePart d y) at hxy
  rw [map_add, hbr, hbr, hbr] at hxy
  change jordanSemisimplePart d ⁅x, y⁆ = ⁅x, jordanSemisimplePart d y⁆ - ⁅y, jordanSemisimplePart d x⁆
  rw [sub_eq_add_neg, lie_skew (jordanSemisimplePart d x) y]
  exact hxy.trans (add_comm _ _)

/-- The complementary nilpotent derivation. -/
def nilpotentLieDerivation (D : LieDerivation k L L) : LieDerivation k L L :=
  D - semisimpleLieDerivation D

theorem isSemisimple_semisimpleLieDerivation (D : LieDerivation k L L) :
    Module.End.IsSemisimple (semisimpleLieDerivation D).toLinearMap :=
  (jordanSemisimplePart_properties D.toLinearMap).2.2.1

theorem isNilpotent_nilpotentLieDerivation (D : LieDerivation k L L) :
    IsNilpotent ((nilpotentLieDerivation D).toLinearMap : End k L) := by
  change IsNilpotent (jordanNilpotentPart D.toLinearMap)
  exact (jordanSemisimplePart_properties D.toLinearMap).2.1

private theorem semisimpleLieDerivation_apply_eq_smul {D : LieDerivation k L L}
    {x : L} {a : k} (h : D x = a • x) : semisimpleLieDerivation D x = a • x := by
  let p : End k k := a • LinearMap.id
  let T : k →ₗ[k] L := (LinearMap.id : End k k).smulRight x
  have hp : p.IsSemisimple := Module.End.IsSemisimple_smul a Module.End.isSemisimple_id
  have hJ : jordanSemisimplePart p = p :=
    jordanSemisimplePart_eq_of_decomposition p 0 p (by simp) hp (Commute.zero_left _) (zero_add _).symm
  have hT : D.toLinearMap.comp T = T.comp p := by
    apply LinearMap.ext
    intro c
    change D (c • x) = (a * c) • x
    rw [map_smul, h, smul_smul, mul_comm]
  have hs := LinearMap.congr_fun (jordanSemisimplePart_intertwines T hT) (1 : k)
  rw [hJ] at hs
  change semisimpleLieDerivation D ((1 : k) • x) = (a * 1) • x at hs
  simpa only [one_smul, mul_one] using hs

/-- In a finite-dimensional Lie algebra with nondegenerate Killing form,
an adjoint-nilpotent element admits a semisimple Euler element of weight two. -/
theorem exists_isSemisimple_ad_lie_eq_two_smul [LieAlgebra.IsKilling k L] (x : L)
    (hx : IsNilpotent (LieAlgebra.ad k L x)) :
    ∃ h : L, (LieAlgebra.ad k L h).IsSemisimple ∧ ⁅h, x⁆ = (2 : k) • x := by
  obtain ⟨h₀, hh₀⟩ := exists_lie_eq_of_isNilpotent_ad x hx
  let D := LieDerivation.ad k L ((2 : k) • h₀)
  have hD : D x = (2 : k) • x := by
    simp only [D, LieDerivation.ad_apply_apply, smul_lie, hh₀]
  obtain ⟨h, hh⟩ := LieDerivation.IsKilling.exists_eq_ad (semisimpleLieDerivation D)
  have hs : LieAlgebra.ad k L h = (semisimpleLieDerivation D).toLinearMap :=
    (LieDerivation.coe_ad_apply_eq_ad_apply h).symm.trans (congrArg LieDerivation.toLinearMap hh)
  refine ⟨h, hs ▸ isSemisimple_semisimpleLieDerivation D, ?_⟩
  exact (LinearMap.congr_fun hs x).trans (semisimpleLieDerivation_apply_eq_smul hD)

end Langlands.Algebra
