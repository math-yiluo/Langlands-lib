import Langlands.Representation.Archimedean.ComplexSphericalLieGroup
import Langlands.Representation.Archimedean.HarishChandraPair

/-! # Recovering the group action from the Lie action -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [TopologicalSpace K]
  [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σ : Representation ℂ K W} {τ : L →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- Every group element is the value at `1` of a one-parameter subgroup with a
tangent in the pair. -/
def HasTangentOneParameterSubgroups (P : HarishChandraPair K L) : Prop :=
  ∀ k : K, ∃ (γ : ℝ → K) (X : L), P.IsTangent γ X ∧
    γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧ γ 1 = k

private theorem action_mem_of_tangent {γ : ℝ → K} {X : L} (hγ : P.IsTangent γ X)
    (hρ : P.IsGKModule ρ π) (S : Subrepresentation ρ)
    {v : V} (hv : v ∈ S) : π X v ∈ S := by
  change π X v ∈ S.toSubmodule
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ hℓ
  have hd := hρ.2.2.1 γ X hγ v ℓ
  have hzero : (fun t => ℓ (ρ (γ t) v)) = fun _ => 0 :=
    funext fun t => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (S.apply_mem_toSubmodule (γ t) hv)
  rw [hzero] at hd
  exact hd.unique (hasDerivAt_const 0 0)

private theorem action_hasDerivAt {γ : ℝ → K} {X : L} (hγ : P.IsTangent γ X)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hρ : P.IsGKModule ρ π)
    (ℓ : V →ₗ[ℂ] ℂ) (v : V) (t : ℝ) :
    HasDerivAt (fun s => ℓ (ρ (γ s) v)) (ℓ (ρ (γ t) (π X v))) t := by
  have hd := hρ.2.2.1 γ X hγ v (ℓ ∘ₗ ρ (γ t))
  rw [← sub_self t] at hd
  refine (hd.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change ℓ (ρ (γ s) v) = ℓ (ρ (γ t) (ρ (γ (s - t)) v))
  rw [← Module.End.mul_apply, ← map_mul, ← hadd, add_sub_cancel]

private theorem eq_zero_of_coefficient_ode {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (A : Module.End ℂ U) (f : ℝ → U →ₗ[ℂ] ℂ)
    (hderiv : ∀ t u, HasDerivAt (fun s => f s u) (f t (A u)) t) (hzero : f 0 = 0) :
    ∀ t u, f t u = 0 := by
  let b := Module.finBasis ℂ U
  let M : Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ :=
    fun i j => b.repr (A (b j)) i
  have hsum (t : ℝ) (j : Fin (Module.finrank ℂ U)) :
      f t (A (b j)) = ∑ i, f t (b i) * M i j := by
    conv_lhs => rw [← b.sum_repr (A (b j))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hz := ComplexSphericalLieGroup.eq_zero_of_hasDerivAt_vecMul (A := M)
    (r := fun s j => f s (b j))
    (fun t => hasDerivAt_pi.mpr fun j => by
      convert hderiv t (b j) using 1
      rw [hsum]
      simp only [Matrix.vecMul, dotProduct])
    (funext fun j => by rw [hzero]; rfl)
  intro t u
  have ht : f t = 0 :=
    b.ext fun j => by simpa using congrFun (congrFun hz t) j
  rw [ht, LinearMap.zero_apply]

/-- A Lie-stable subspace of a locally finite pair module is group-stable when
every group element lies on a one-parameter subgroup of the pair. -/
theorem group_stable_of_lie_stable (hP : P.HasTangentOneParameterSubgroups)
    (hρ : P.IsGKModule ρ π) (S : Submodule ℂ V) (hS : ∀ X, ∀ v ∈ S, π X v ∈ S) :
    ∀ k, ∀ v ∈ S, ρ k v ∈ S := by
  intro k v hv
  obtain ⟨γ, X, hγ, h0, hadd, h1⟩ := hP k
  let E := FiniteVectors.orbitSubrepresentation ρ v
  let U := S ⊓ E.toSubmodule
  have : FiniteDimensional ℂ E.toSubmodule := hρ.1 v
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le inf_le_right
  let A : Module.End ℂ U :=
    (π X).restrict fun u hu => ⟨hS X u hu.1, action_mem_of_tangent hγ hρ E hu.2⟩
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro ℓ hℓ
  let f (t : ℝ) : U →ₗ[ℂ] ℂ := ℓ ∘ₗ ρ (γ t) ∘ₗ U.subtype
  have hderiv (t : ℝ) (u : U) : HasDerivAt (fun s => f s u) (f t (A u)) t :=
    action_hasDerivAt hγ hadd hρ ℓ u t
  have hzero : f 0 = 0 := by
    ext u
    change ℓ (ρ (γ 0) u) = 0
    rw [h0, map_one, Module.End.one_apply]
    exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ u u.property.1
  exact h1 ▸ eq_zero_of_coefficient_ode A f hderiv hzero 1
    ⟨v, hv, FiniteVectors.self_mem_orbitSpan ρ v⟩

/-- A Lie intertwiner of locally finite pair modules intertwines their group
actions when every group element lies on a one-parameter subgroup of the pair. -/
theorem intertwines_group_of_lie (hP : P.HasTangentOneParameterSubgroups)
    (hρ : P.IsGKModule ρ π) (hσ : P.IsGKModule σ τ)
    (T : V →ₗ[ℂ] W) (hT : ∀ X v, T (π X v) = τ X (T v)) :
    ∀ k v, T (ρ k v) = σ k (T v) := by
  intro k v
  obtain ⟨γ, X, hγ, h0, hadd, h1⟩ := hP k
  let E := FiniteVectors.orbitSubrepresentation ρ v
  have : FiniteDimensional ℂ E.toSubmodule := hρ.1 v
  let A : Module.End ℂ E.toSubmodule :=
    (π X).restrict fun _ hu => action_mem_of_tangent hγ hρ E hu
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let f (t : ℝ) : E.toSubmodule →ₗ[ℂ] ℂ :=
    (ℓ ∘ₗ T ∘ₗ ρ (γ t) - ℓ ∘ₗ σ (γ t) ∘ₗ T) ∘ₗ E.toSubmodule.subtype
  have hderiv (t : ℝ) (u : E.toSubmodule) : HasDerivAt (fun s => f s u) (f t (A u)) t := by
    have h₁ := action_hasDerivAt hγ hadd hρ (ℓ ∘ₗ T) u t
    have h₂ := action_hasDerivAt hγ hadd hσ ℓ (T u) t
    rw [← hT X] at h₂
    exact h₁.sub h₂
  have hzero : f 0 = 0 := by
    ext u
    change ℓ (T (ρ (γ 0) u)) - ℓ (σ (γ 0) (T u)) = 0
    rw [h0, map_one, map_one, Module.End.one_apply, Module.End.one_apply, sub_self]
  rw [← h1, map_sub]
  exact eq_zero_of_coefficient_ode A f hderiv hzero 1 ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩

end Langlands.Archimedean.HarishChandraPair
