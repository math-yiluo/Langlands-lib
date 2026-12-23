import Langlands.Representation.RealReductive.CayleyChangeChamber
import Langlands.Representation.RealReductive.ScalarExtensionSum

/-! # Isometric equivalence across chambers and the commutant dimension -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace Classical
namespace Langlands.RealReductive
universe u v w z k i
variable {G : Type v} [Group G] [TopologicalSpace G]
set_option maxHeartbeats 2400000

namespace HilbertRepresentation
variable {π : HilbertRepresentation.{v,w} G} {ρ : HilbertRepresentation.{v,z} G}
  {ι : Type i} [Fintype ι] {τ : ι → HilbertRepresentation.{v,k} G}

/-- The sum of mutually orthogonal isometric inclusions as a unitary map. -/
def orthogonalBlockEquiv (j : (a : ι) → (τ a).Space →ₗᵢ[ℂ] π.Space)
    (ho : ∀ a b, a ≠ b → ∀ x y, ⟪j a x, j b y⟫_ℂ = 0)
    (hs : Function.Surjective (fun x : (a : ι) → (τ a).Space => ∑ a, j a (x a))) :
    PiLp 2 (fun a => (τ a).Space) ≃ₗᵢ[ℂ] π.Space := by
  let L : PiLp 2 (fun a => (τ a).Space) →ₗ[ℂ] π.Space :=
    { toFun := fun x => ∑ a, j a (x a)
      map_add' := by intro x y; simp only [PiLp.add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := by intro r x; simp only [PiLp.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply] }
  have hnorm (x : PiLp 2 (fun a => (τ a).Space)) : ‖L x‖ = ‖x‖ := by
    have hi : ⟪L x,L x⟫_ℂ = ⟪x,x⟫_ℂ := by
      change ⟪∑ a, j a (x a), ∑ b, j b (x b)⟫_ℂ = _
      rw [sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum,Finset.sum_eq_single a (fun b _ h => ho a b h.symm _ _)
        (fun h => (h (Finset.mem_univ _)).elim)]
      exact (j a).inner_map_map _ _
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq] using congrArg (fun c : ℂ => RCLike.re c) hi
  refine LinearIsometryEquiv.ofSurjective (⟨L,hnorm⟩ : _ →ₗᵢ[ℂ] _) ?_
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨WithLp.toLp 2 x,hx⟩

/-- Two orthogonal decompositions into the same blocks give a unitary
intertwiner. No irreducibility is needed. -/
theorem IsOrthogonalBlockSum.exists_isometryEquiv (hp : π.IsOrthogonalBlockSum τ)
    (hr : ρ.IsOrthogonalBlockSum τ) :
    ∃ e : π.Space ≃ₗᵢ[ℂ] ρ.Space, ∀ g x, e (π.action g x) = ρ.action g (e x) := by
  obtain ⟨j,hj,ho,hs⟩ := hp
  obtain ⟨f,hf,ht,hu⟩ := hr
  let E := orthogonalBlockEquiv (π := π) (τ := τ) j ho hs
  let D := orthogonalBlockEquiv (π := ρ) (τ := τ) f ht hu
  refine ⟨E.symm.trans D,fun g x => ?_⟩
  obtain ⟨y,rfl⟩ := E.surjective x
  let z : PiLp 2 (fun a => (τ a).Space) := WithLp.toLp 2 (fun a => (τ a).action g (y a))
  have he : E z = π.action g (E y) := by
    change ∑ a, j a ((τ a).action g (y a)) = π.action g (∑ a, j a (y a))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => hj a g _
  change D (E.symm _) = ρ.action g (D (E.symm _))
  rw [← he,E.symm_apply_apply,E.symm_apply_apply]
  change ∑ a, f a ((τ a).action g (y a)) = ρ.action g (∑ a, f a (y a))
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => hf a g _

end HilbertRepresentation

namespace ParabolicPair
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (H : P.splitPart) (hH : P.IsRegularDirection H)

theorem exists_isometryEquiv_withRegular (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData σ ν) (hν : ∀ X, (ν X).re = 0) :
    ∃ e : ((P.withRegular H hH).normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      ∀ g x, e (((P.withRegular H hH).normalizedInduction σ ν).action g x) =
        (P.normalizedInduction σ ν).action g (e x) := by
  have hI := connectedRealPointsInnerType _ _ R hR
  obtain ⟨_,δ,hδ⟩ := (P.withRegular H hH).exists_isOrthogonalSumOf_normalizedInduction σ ν hI
    hd.isIrreducible hd.isUnitary hν
  exact hδ.blocks.exists_isometryEquiv (P.isOrthogonalSumOf_of_withRegular σ ν H hH hR hd hν hδ).blocks

/-- The dimension used to bound the number of summands is chamber independent. -/
theorem finrank_commutant_withRegular (hR : R.IsConnectedRealPoints)
    (hd : P.IsBasicData σ ν) (hν : ∀ X, (ν X).re = 0) :
    Module.finrank ℂ ((P.withRegular H hH).normalizedInduction σ ν).commutant =
      Module.finrank ℂ (P.normalizedInduction σ ν).commutant := by
  have hI := connectedRealPointsInnerType _ _ R hR
  let Q := P.withRegular H hH
  have hu := P.isUnitary_normalizedInduction σ ν hI hd.isUnitary hν
  have hv := Q.isUnitary_normalizedInduction σ ν hI hd.isUnitary hν
  let := P.finiteDimensional_commutant_normalizedInduction σ ν hI hd.isIrreducible hd.isUnitary hν
  let := Q.finiteDimensional_commutant_normalizedInduction σ ν hI hd.isIrreducible hd.isUnitary hν
  obtain ⟨e,he⟩ := P.exists_isometryEquiv_withRegular σ ν H hH hR hd hν
  have he' : ∀ g x, e.symm ((P.normalizedInduction σ ν).action g x) =
      (Q.normalizedInduction σ ν).action g (e.symm x) := by
    intro g x
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective
      (HilbertRepresentation.extendCommutant_injective e.toLinearIsometry he hu))
    (LinearMap.finrank_le_finrank_of_injective
      (HilbertRepresentation.extendCommutant_injective e.symm.toLinearIsometry he' hv))

end ParabolicPair
end Langlands.RealReductive
