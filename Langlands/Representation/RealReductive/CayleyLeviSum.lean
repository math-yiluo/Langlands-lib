import Langlands.Representation.RealReductive.CayleyLeviParameter
import Langlands.Representation.RealReductive.AdjacentWallKernel

/-! # The wall sum in compact Levi Cartan coordinates -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped TensorProduct Classical
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra}

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "Z" => rankOneRootKernel α
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "L" => P.wallLeviForm hh Q hQ
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
local notation "J" => P.wallLeviTangent hh hα ht Q hQ
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "Δ" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "W" => R.compactWeylGroup k
local notation "C" => P.compactWallChart hh

/-- Inverse compact Weyl action followed by projection along the normal.
For an element preserving the normal line the projection is redundant. -/
def wallLeviWeylMap (j : W) : B →ₗ[ℝ] B :=
  (A).symm.toLinearMap.comp <| (LinearMap.fst ℝ Z ℝ).comp <|
    (C).symm.toLinearMap.comp <| (discreteSeriesWeylInverse ht j).toLinearEquiv.toLinearMap.comp J

local notation "D" => P.wallLeviWeylMap hh hα ht Q hQ

theorem wallLeviTangent_injective : Function.Injective J := by
  intro x y he
  apply (A).injective
  exact Subtype.ext (Subtype.ext (congrArg (fun v : k => (v : R.lieAlgebra)) he))

theorem wallLeviTangent_proj (hr : R.IsRoot k β) (hg : R.compactCartanCorootGenerator β = N)
    (x : k) (hx : β x = 0) : J ((A).symm ((C).symm x).1) = x := by
  rw [P.eq_inverseCayleyRoot_of_generator hh ht hr hg] at hx
  obtain ⟨⟨z,t⟩,rfl⟩ := (C).surjective x
  rw [P.inverseCayleyRoot_apply hh.1 _ z.val t rfl] at hx
  have ht₀ : t = 0 := by simpa using hx
  subst t
  rw [LinearEquiv.symm_apply_apply]
  change T (A ((A).symm z)) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [compactWallChart_apply, zero_smul, add_zero]
  rfl

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

include hg in
theorem wallLeviTangent_weylMap (hr : R.IsRoot k β) {j : W}
    (hj : j ∈ P.wallNormalFiber hh ht β) (x : B) :
    J (D j x) = discreteSeriesWeylInverse ht j (J x) :=
  P.wallLeviTangent_proj hh hα ht Q hQ hr hg _ (P.wallNormalFiber_kernel hh ht hr hj (A x))

include hg in
theorem wallLeviWeylMap_bijective (hr : R.IsRoot k β) {j : W}
    (hj : j ∈ P.wallNormalFiber hh ht β) : Function.Bijective (D j) := by
  suffices hi : Function.Injective (D j) from ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  intro x y he
  apply P.wallLeviTangent_injective hh hα ht Q hQ
  apply (discreteSeriesWeylInverse ht j).injective
  change discreteSeriesWeylInverse ht j (J x) = discreteSeriesWeylInverse ht j (J y)
  rw [← P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hj, he,
    P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hj]

include ha hg in
set_option maxHeartbeats 800000 in
theorem wallKernelSum_eq_levi (lam : k →ₗ[ℝ] ℂ) (z : Z) :
    P.wallKernelSum hh ht S β lam z = ∑ j ∈ P.wallNormalFiber hh ht β,
      normalizedCompactCharacterTerm V (L lam) (D j ((A).symm z)) := by
  have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ from Finset.mem_insert_self _ _)
  apply Finset.sum_congr rfl
  intro j hj
  have he := P.wallLeviTangent_weylMap hh hα ht Q hQ hg hr hj ((A).symm z)
  change T (A (D j ((A).symm z))) = discreteSeriesWeylInverse ht j (T (A ((A).symm z))) at he
  rw [LinearEquiv.apply_symm_apply] at he
  rw [← he, P.wallKernelTerm_eq_levi hh hα ht Q hQ ha hg, LinearEquiv.symm_apply_apply]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
