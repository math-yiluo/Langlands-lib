import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLinearDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagRoots
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTits
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLDiagonal
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.WeylGeometry

/-! # Complete linear flags with the signed Tits representatives -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SmoothModel Langlands.GeneralLinear
  Langlands.NormalizedIntertwining.Archimedean SelfDualBlocks

variable {n : ℕ} {K : Type} [RCLike K]

theorem complete_based (p : Equiv.Perm (Fin n)) : BasedPermutation completeLabel completeLabel p := by
  have hi := (@completeLabel_strictMono n).injective
  refine ⟨fun i j => ⟨fun h => by rw [hi h],fun h => congrArg _ (p.injective (hi h))⟩,?_⟩
  exact fun i j h hij => (hij.ne (hi h)).elim

private theorem tits_one : titsLift K (1 : Equiv.Perm (Fin n)) = 1 := by
  have he := titsLift_mul_of_length_additive K (x := (1 : Equiv.Perm (Fin n))) (y := 1)
    (by rw [one_mul,permutationInversionCount_one,Nat.zero_add])
  rw [one_mul] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

private theorem tits_ascent (p : Equiv.Perm (Fin n)) (k l : Fin n) (hkl : k.val + 1 = l.val)
    (hp : p⁻¹ k < p⁻¹ l) :
    titsLift K (Equiv.swap k l * p) = titsLift K (Equiv.swap k l) * titsLift K p := by
  apply titsLift_mul_of_length_additive
  have hd : (p⁻¹ * simpleReflection k l) l < (p⁻¹ * simpleReflection k l) k := by
    simpa only [simpleReflection,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] using hp
  have e := permutationInversionCount_mul_simpleReflection hkl hd
  rw [← permutationInversionCount_inv (Equiv.swap k l * p),mul_inv_rev]
  change _ = permutationInversionCount n (simpleReflection k l) + _
  rw [permutationInversionCount_simpleReflection hkl,add_comm]
  simpa only [simpleReflection,mul_assoc,Equiv.swap_mul_self,mul_one,permutationInversionCount_inv,
    Equiv.swap_inv] using e.symm

namespace FlagPair

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)} (P : FlagPair R completeLabel)
  (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)
  (h : ∀ p : Equiv.Perm (Fin n), Transports P.pair.leviSubgroup P.pair.leviSubgroup (titsLift K p))

include hu in
theorem tits_diagonal (p : Equiv.Perm (Fin n)) (H : P.pair.splitPart) (i : Fin n) :
    ((WeylLift.ofLevi (h p)).split H).val i i = H.val (p i) (p i) := by
  let X := (WeylLift.ofLevi (h p)).split H
  have he : R.ad (titsLift K p) X.val = H.val := R.ad_ad_inv _ _
  rw [R.ad_apply,hu,MonoidHom.id_apply] at he
  have he' : H.val * (titsLift K p).val = (titsLift K p).val * X.val := by
    rw [← he, mul_assoc,Units.inv_mul,mul_one]
  have e := congrArg (fun A : Matrix (Fin n) (Fin n) K => A (p i) i) he'
  have d := P.scalar_of_injective completeLabel_strictMono.injective
  rw [← (d H.val H.property).1.diagonal_diag, ← (d X.val X.property).1.diagonal_diag,
    Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diag_apply,Matrix.diag_apply,
    mul_comm (H.val (p i) (p i))] at e
  have hn : (titsLift K p).val (p i) i ≠ 0 := by
    rw [linearTits_eq,monomial_apply]
    simp
  exact (mul_left_cancel₀ hn e).symm

include hu hd in
theorem tits_compact (p : Equiv.Perm (Fin n)) : titsLift K p ∈ R.maximalCompact := by
  rw [R.mem_maximalCompact_iff_dagger_mul_self,hu,hd]
  have hm : (titsLift K p).val ∈ Matrix.unitaryGroup (Fin n) K := titsLift_mem_unitaryCompact p
  exact (Matrix.mem_unitaryGroup_iff'.mp hm)

/-- The complete flag root directions, with all permutation labels realized on the same pair. -/
def glDirections : LinearDirections P.pair n where
  lift p := WeylLift.ofLevi (h p)
  compact p := tits_compact hu hd p
  one := tits_one
  ascent := tits_ascent
  ray i j := P.pair.rootRay (P.entryWeight i j)
  cover := by
    rintro _ ⟨α,hα,rfl⟩
    obtain ⟨i,j,hij,rfl⟩ := P.root_eq_entryWeight hd hα
    exact ⟨i,j,hij,rfl⟩
  positive p i j hij := by
    have hr := P.entryWeight_root hd (ArchimedeanGLFactor.mem_glLie R hu) hij
    rw [WeylLift.mem_positiveDirections _ hr,P.entryWeight_apply,P.tits_diagonal hu h,P.tits_diagonal hu h]
    change 0 < P.entryWeight (p i) (p j) P.pair.regularElement ↔ _
    rw [P.entryWeight_regular,sub_pos,Int.cast_lt,completeLabel_strictMono.lt_iff_lt]
  trans := P.entryRay_trans hd (ArchimedeanGLFactor.mem_glLie R hu)

end FlagPair

def glRealDirections (n : ℕ) : LinearDirections (glRealComplete n).pair n :=
  (glRealComplete n).glDirections rfl rfl fun p => (glReal_based (complete_based p)).1

def glComplexDirections (n : ℕ) : LinearDirections (glComplexComplete n).pair n :=
  (glComplexComplete n).glDirections rfl rfl fun p => (glComplex_based (complete_based p)).1

theorem glRealDirections_lift (p : Equiv.Perm (Fin n)) :
    (glRealDirections n).lift p = glRealTitsLift (complete_based p) := rfl

theorem glComplexDirections_lift (p : Equiv.Perm (Fin n)) :
    (glComplexDirections n).lift p = glComplexTitsLift (complete_based p) := rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
