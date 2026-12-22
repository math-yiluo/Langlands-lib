import Langlands.Representation.RealReductive.CayleyCorootFamily

/-! # Chamber order on a coroot family -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private sub_splitProj_mem from Langlands.Representation.RealReductive.ZeroLeviMinimalPair
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000
namespace ParabolicPair
variable (Q P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
local notation "B" => ParabolicPair.componentPair (Q.zeroLeviParabolic P hle)

/-- Projection of split parts for the component pair of a zero Levi. -/
def componentSplitProjection : P.splitPart →ₗ[ℝ] (B).splitPart where
  toFun H := ⟨(H : A) - Q.splitProj H, sub_splitProj_mem P Q hle H.property⟩
  map_add' X Y := Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
  map_smul' r X := Subtype.ext (by simp only [Submodule.coe_smul_of_tower, map_smul, smul_sub,
    RingHom.id_apply])

/-- A positive restricted root of the component pair extends to a positive
restricted root by zero on the projected-out split part. -/
theorem positiveRoot_comp_componentSplitProjection {β : Module.Dual ℝ (B).splitPart}
    (hb : β ∈ (B).positiveRoots) : β.comp (Q.componentSplitProjection P hle) ∈ P.positiveRoots := by
  let γ := β.comp (Q.componentSplitProjection P hle)
  have hp : 0 < γ P.regularElement := hb.2
  have hle' : (B).rootSpace β ≤ P.rootSpace γ := by
    intro X hX
    obtain ⟨hm,hbX⟩ := (B).mem_rootSpace.mp hX
    have hl := (Q.mem_connectedZeroLevi_iff.mp hm).1
    refine P.mem_rootSpace.mpr ⟨hl.1,fun H => ?_⟩
    have he := hbX (Q.componentSplitProjection P hle H)
    change ((H : A) - Q.splitProj H) * X - X * ((H : A) - Q.splitProj H) = γ H • X at he
    rw [sub_mul, mul_sub, (hl.2 _ (Q.splitProj_mem H)).eq] at he
    rw [← he]
    abel
  refine ⟨⟨?_, fun h => hb.1.2 (le_bot_iff.mp (h ▸ hle'))⟩,hp⟩
  intro he
  change γ = 0 at he
  rw [he, LinearMap.zero_apply] at hp
  exact lt_irrefl _ hp
end ParabolicPair

namespace RealReductiveGroup.CorootFamily
variable {n : ℕ} (F : R.CorootFamily n) (P : ParabolicPair R)
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- In the order of the family, the first nonzero value of a positive
restricted root on the coroots must be positive. -/
def InChamberOrder : Prop := ∀ γ ∈ P.positiveRoots, ∀ i,
  (∀ j, j < i → γ ((F.C j).corootInSplitPart P hP) = 0) →
    0 ≤ γ ((F.C i).corootInSplitPart P hP)

variable (F : R.CorootFamily (n+1))
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (Q : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (hQ : Q.splitPart = Submodule.span ℝ ({(((F.C 0).coroot : R.lieAlgebra) : A)} : Set A))
local notation "B" => ParabolicPair.componentPair (Q.zeroLeviParabolic P hle)
local notation "F₁" => F.tail P hP Q hle hQ

theorem head_closed (hc : F.InChamberOrder P hP) :
    ∀ γ ∈ P.positiveRoots, 0 ≤ γ ((F.C 0).corootInSplitPart P hP) :=
  fun γ hg => hc γ hg 0 fun j hj => (Fin.not_lt_zero j hj).elim

theorem tail_splitPart : (B).splitPart = ((F₁).h.toSubmodule ⊓ Q.zeroLevi.identityComponent.pSpace).map
    Q.zeroLevi.identityComponent.lieAlgebra.toSubmodule.subtype :=
  Q.componentPair_splitPart_partialLeviCartan P hP hle

include hQ in
theorem projection_head : Q.componentSplitProjection P hle ((F.C 0).corootInSplitPart P hP) = 0 := by
  apply Subtype.ext
  apply sub_eq_zero.mpr
  apply Eq.symm
  apply Q.splitProj_of_mem
  rw [hQ]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem projection_succ (i : Fin n) :
    Q.componentSplitProjection P hle ((F.C i.succ).corootInSplitPart P hP) =
      ((F₁).C i).corootInSplitPart B (F.tail_splitPart P hP Q hle hQ) := by
  let H := ((F₁).C i).corootInSplitPart B (F.tail_splitPart P hP Q hle hQ)
  have hz : Q.splitProj (H : A) = 0 := H.property.2
  exact Subtype.ext ((congrArg (fun Z : A => (H : A) - Z) hz).trans (sub_zero _))

/-- Lexicographic chamber order passes to the restricted family. -/
theorem tail_inChamberOrder (hc : F.InChamberOrder P hP) :
    (F₁).InChamberOrder B (F.tail_splitPart P hP Q hle hQ) := by
  intro β hb i hi
  have hm := Q.positiveRoot_comp_componentSplitProjection P hle hb
  rw [← F.projection_succ P hP Q hle hQ i]
  apply hc _ hm i.succ
  intro j hj
  rw [LinearMap.comp_apply]
  cases j using Fin.cases with
  | zero => rw [F.projection_head P hP Q hle hQ, map_zero]
  | succ j =>
    rw [F.projection_succ P hP Q hle hQ j]
    exact hi j (Fin.succ_lt_succ_iff.mp hj)

end RealReductiveGroup.CorootFamily
end Langlands.RealReductive
