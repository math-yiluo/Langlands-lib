import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalBlockCenterAction

/-! # A one-block projection over each Levi parameter -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean.Kostant
open Langlands.Classification.SegmentProductCuspidalEmbedding UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (s : Fin B.length → ℂ) (p q : Fin B.length)
  (σ : Equiv.Perm (Fin (B.size p))) (hσ : Function.Involutive σ) (a : Fin (B.size p) → ℂ)
  (τ : Equiv.Perm (Fin (B.size q))) (hτ : Function.Involutive τ) (b : Fin (B.size q) → ℂ)
local notation "M" => blockRanks B Unit
local notation "L" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ M))
local notation "χ" => realPairedNormalizedCharacter σ hσ a
local notation "ψ" => realPairedNormalizedCharacter τ hτ b

/-- The block parameter with the inducing twist restored, counted with multiplicity. -/
def realDiagonalShiftedSupport {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : Multiset ℂ :=
  (List.ofFn a : Multiset ℂ).map (fun v => v + z)

theorem realDiagonalBlockCenter_eq_iff (μ : ∀ i, Fin (M i) → ℂ) :
    (matrixLeviDiagonalCharacter M μ).comp (realDiagonalBlockCenter B s p) = χ ↔
    realDiagonalBlockSupport B μ p = realDiagonalShiftedSupport a (s p) := by
  have h : realDiagonalBlockSupport B μ p =
      realDiagonalShiftedSupport (realDiagonalBlockParameter B s p μ) (s p) := by
    rw [realDiagonalShiftedSupport,Multiset.map_coe,List.map_ofFn,ofFn_multiset_eq_sum]
    simp only [realDiagonalBlockSupport,Function.comp_apply,realDiagonalBlockParameter,sub_add_cancel]
  rw [realDiagonalBlockCenter_character B s p μ σ hσ,realPairedNormalizedCharacter_eq_iff,
    ← Multiset.coe_eq_coe,h,realDiagonalShiftedSupport,realDiagonalShiftedSupport,
    Multiset.map_eq_map (fun _ _ h => add_right_cancel h)]

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (G : GLProd ℂ (blockRanks B Unit) →ₗ⁅ℂ⁆ Module.End ℂ W) (f : V →ₗ[ℂ] W) (T : Submodule ℂ W)

/-- A fixed central operator on one block suffices when the other block acts
through its specified character on the input. -/
def RealDiagonalLocalProjectionStatement : Prop :=
  p ≠ q → (∀ i, i = p ∨ i = q) →
  (∀ z x, lift ℂ G (realDiagonalBlockCenter B s q z).val (f x) = ψ z • f x) →
  (∃ z, χ z ≠ 0 ∧ ∀ x, lift ℂ G (realDiagonalBlockCenter B s p z).val (f x) ∈ T) →
  ∀ μ : ∀ i, Fin (M i) → ℂ,
    (∑ i, realDiagonalBlockSupport B μ i) =
      realDiagonalShiftedSupport a (s p) + realDiagonalShiftedSupport b (s q) →
    ∃ y : L, matrixLeviDiagonalCharacter M μ y ≠ 0 ∧ ∀ x, lift ℂ G y.val (f x) ∈ T

theorem realDiagonalLocalProjection :
    RealDiagonalLocalProjectionStatement B s p q σ hσ a τ hτ b G f T := by
  rintro hne hall hq ⟨z,hz,ht⟩ μ hμ
  let ν := matrixLeviDiagonalCharacter M μ
  by_cases he : ν.comp (realDiagonalBlockCenter B s q) = ψ
  · have huniv : (Finset.univ : Finset (Fin B.length)) = {p,q} := by
      ext i
      simp [hall i]
    rw [huniv,Finset.sum_pair hne,(realDiagonalBlockCenter_eq_iff B s q τ hτ b μ).mp he] at hμ
    have hp := (realDiagonalBlockCenter_eq_iff B s p σ hσ a μ).mpr (add_right_cancel hμ)
    refine ⟨realDiagonalBlockCenter B s p z,?_,ht⟩
    exact (DFunLike.congr_fun hp z).trans_ne hz
  · obtain ⟨w,hw⟩ := Function.ne_iff.mp (show (⇑(ν.comp (realDiagonalBlockCenter B s q))) ≠ ⇑ψ from
      fun h => he (DFunLike.coe_injective h))
    refine ⟨realDiagonalBlockCenter B s q w - algebraMap ℂ L (ψ w),?_,?_⟩
    · rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply]
      exact sub_ne_zero.mpr hw
    · intro x
      rw [Subalgebra.coe_sub,Subalgebra.coe_algebraMap,map_sub,AlgHom.commutes,
        LinearMap.sub_apply,Module.algebraMap_end_apply,hq,sub_self]
      exact T.zero_mem

#check RealDiagonalLocalProjectionStatement
end Langlands.NormalizedIntertwining.Archimedean
