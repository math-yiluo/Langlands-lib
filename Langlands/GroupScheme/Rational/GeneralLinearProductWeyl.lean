import Langlands.GroupScheme.Rational.GeneralLinearProductPinning
import Langlands.LinearAlgebra.SimpleReflectionWords
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Perm.Sign

/-! # The Weyl group of the general linear product -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.DominantTriangular

namespace Langlands.GroupScheme.GeneralLinearProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I] (k : Type u) [Field k]

local notation "coords" => Option (I × Fin n)
local notation "W" => (I → Equiv.Perm (Fin n))
local notation "T" => diagonalFactorTorus n I (CommRingCat.of k)
local notation "C" => splitTorus.characterLatticeEquiv k coords
local notation "P" => diagonalRootDatum n I k
local notation "A" => diagonalPermutationAction n I k

private theorem closure_diagonalRootSwap :
    Subgroup.closure (Set.range (diagonalRootSwap n I)) = (⊤ : Subgroup W) := by
  apply top_unique
  intro w _
  apply Subgroup.pi_mem_of_mulSingle_mem w
  intro i
  let e : Equiv.Perm (Fin n) →* W := MonoidHom.mulSingle (fun _ => Equiv.Perm (Fin n)) i
  change e (w i) ∈ _
  induction w i using Equiv.Perm.swap_induction_on with
  | one => exact (map_one e).symm ▸ (Subgroup.one_mem _)
  | swap_mul p j l hjl hp =>
    rw [map_mul]
    apply Subgroup.mul_mem _ ?_ hp
    apply Subgroup.subset_closure
    refine ⟨⟨i, ⟨(j, l), hjl⟩⟩, ?_⟩
    funext a
    by_cases h : a = i <;> simp [e, MonoidHom.mulSingle_apply, diagonalRootSwap, h]

omit [DecidableEq I] in
theorem diagonalPermutationAction_injective : Function.Injective (A) := by
  classical
  intro w v h
  have he (c : coords) :
      (diagonalCoordinatePerm n I w).symm c = (diagonalCoordinatePerm n I v).symm c := by
    let m : coords → ℤ := Pi.single ((diagonalCoordinatePerm n I w).symm c) 1
    have hc : (C) ((A) w ((C).symm m)) c = (C) ((A) v ((C).symm m)) c :=
      congrArg (fun f : characterLattice T ≃ₗ[ℤ] characterLattice T => (C) (f ((C).symm m)) c) h
    simp only [characterLatticeEquiv_diagonalPermutationAction, Function.comp_apply,
      AddEquiv.apply_symm_apply] at hc
    by_contra hne
    simp [m, Pi.single_apply] at hc
    exact hne hc.symm
  funext i
  have hi : (w i).symm = (v i).symm := Equiv.ext fun j =>
    congrArg Prod.snd (Option.some.inj (he (some (i, j))))
  exact congrArg Equiv.symm hi

private theorem diagonalPermutationAction_mem_reflectionGroup (w : W) :
    (A) w ∈ reflectionGroup (P) := by
  have h : Subgroup.closure (Set.range (diagonalRootSwap n I)) ≤
      (reflectionGroup (P)).comap (A) := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨a, rfl⟩
    change (A) (diagonalRootSwap n I a) ∈ reflectionGroup (P)
    rw [← diagonalRootDatum_reflection]
    exact reflection_mem_reflectionGroup (P) a
  apply h
  rw [closure_diagonalRootSwap]
  trivial

/-- The Weyl group of the diagonal product datum is the product of the matrix
permutation groups. -/
def diagonalWeylGroupEquiv : W ≃* reflectionGroup (P) :=
  MulEquiv.ofBijective ((A).codRestrict (reflectionGroup (P))
    (diagonalPermutationAction_mem_reflectionGroup n I k)) (by
    refine ⟨fun _ _ h => diagonalPermutationAction_injective n I k (congrArg Subtype.val h), ?_⟩
    have h : reflectionGroup (P) ≤ (A).range := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨a, rfl⟩
      exact ⟨diagonalRootSwap n I a, (diagonalRootDatum_reflection n I k a).symm⟩
    intro w
    obtain ⟨v, hv⟩ := h w.property
    exact ⟨v, Subtype.ext hv⟩)

theorem diagonalWeylGroupEquiv_val (w : W) :
    (diagonalWeylGroupEquiv n I k w).val = (A) w := rfl

/-- The sign of a family of block permutations is the product of their signs. -/
def diagonalPermutationSign : W →* ℤˣ where
  toFun w := ∏ i, Equiv.Perm.sign (w i)
  map_one' := by simp
  map_mul' w v := by simp [Finset.prod_mul_distrib]

theorem det_diagonalPermutationAction (w : W) :
    LinearMap.det ((A) w).toLinearMap = ∏ i, (Equiv.Perm.sign (w i) : ℤ) := by
  let : Module.Free ℤ (characterLattice T) := Module.Free.of_equiv (C).symm.toIntLinearEquiv
  let : Module.Finite ℤ (characterLattice T) := Module.Finite.equiv (C).symm.toIntLinearEquiv
  have he : LinearEquiv.det.comp (A) = diagonalPermutationSign n I := by
    apply MonoidHom.eq_of_eqOn_dense (closure_diagonalRootSwap n I)
    rintro _ ⟨a, rfl⟩
    apply Units.ext
    change ((LinearEquiv.det ((A) (diagonalRootSwap n I a)) : ℤˣ) : ℤ) =
      (↑(∏ i, Equiv.Perm.sign (diagonalRootSwap n I a i)) : ℤ)
    rw [LinearEquiv.coe_det, ← diagonalRootDatum_reflection,
      LinearAlgebra.WeylCharacter.det_reflection]
    rw [Finset.prod_eq_single a.1]
    · simp [diagonalRootSwap, Equiv.Perm.sign_swap a.2.property]
    · intro i _ hi
      simp [diagonalRootSwap, hi]
    · simp
  have h := congrArg (fun f : W →* ℤˣ => (f w : ℤ)) he
  change (↑(LinearEquiv.det ((A) w)) : ℤ) = ↑(∏ i, Equiv.Perm.sign (w i)) at h
  rw [LinearEquiv.coe_det, show (↑(∏ i, Equiv.Perm.sign (w i)) : ℤ) =
    ∏ i, (Equiv.Perm.sign (w i) : ℤ) from map_prod (Units.coeHom ℤ) _ _] at h
  exact h

end Langlands.GroupScheme.GeneralLinearProduct
