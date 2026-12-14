import Langlands.Shimura.Unitary.KottwitzSimilitudeProduct
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Topology of a product chart over a local field -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Topology Langlands.BaseChange.Unitary Langlands.LocalGalois

namespace Langlands.Shimura.KottwitzLocal.SimilitudeProduct

universe u v
variable {k A I : Type*} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Ring A] [Algebra k A] {n : ℕ}
  {S : I → Type*} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]
  {σ : AlgebraInvolution k A} {C : ∀ i, SimilitudeModel.{u,v} (S i) n}
  (P : SimilitudeProduct σ C)

theorem embedding_of_scalar {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    [Module.Finite k A] [ContinuousSMul k A] (f : A →+* B) (hf : Function.Injective f)
    (hc : ∀ x : k, ∀ b : B, f (algebraMap k A x) * b = b * f (algebraMap k A x))
    (h : Continuous (fun x : k => f (algebraMap k A x))) : IsEmbedding f := by
  let : NontriviallyNormedField k := localNormedField k
  let : CompleteSpace k := localNormedField_complete k
  let : Algebra k B := (f.comp (algebraMap k A)).toAlgebra' hc
  let : ContinuousSMul k B := continuousSMul_of_algebraMap k B h
  let g : A →ₐ[k] B := { toRingHom := f, commutes' := fun _ => rfl }
  exact (LinearMap.isClosedEmbedding_of_injective (f := g.toLinearMap)
    (LinearMap.ker_eq_bot.mpr hf)).isEmbedding

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Module.Finite k A]
  [ContinuousSMul k A]

theorem matrix_embedding (hs : Continuous P.scalar) : IsEmbedding P.matrix := by
  apply embedding_of_scalar (k := k) P.matrix.toRingHom P.matrix.injective
  · intro x b
    obtain ⟨a,rfl⟩ := P.matrix.surjective b
    exact (map_mul P.matrix _ _).symm.trans
      ((congrArg P.matrix (Algebra.commutes x a)).trans (map_mul P.matrix _ _))
  · refine continuous_pi fun i => continuous_pi fun w => continuous_pi fun j =>
      continuous_pi fun l => ?_
    change Continuous (fun x => P.matrix (algebraMap k A x) i w j l)
    simp only [P.central, SimilitudeModel.scalarMatrix_apply]
    by_cases h : j = l
    · simp only [h, ite_true]
      exact (continuous_apply w).comp ((C i).scalar_closedEmbedding.continuous.comp
        ((continuous_apply i).comp hs))
    · simp only [h, ite_false]
      exact continuous_const

variable [∀ i, IsTopologicalRing (S i)] [∀ i, T2Space (S i)] [Nontrivial (∀ i, S i)]

omit [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [Module.Finite k A]
    [ContinuousSMul k A] in
theorem scalar_embedding (hs : Continuous P.scalar) : IsEmbedding P.scalar := by
  exact embedding_of_scalar (k := k) P.scalar P.scalar.injective (fun _ _ => mul_comm _ _) hs

/-- A continuous diagonal map suffices for the topological group comparison. -/
def localEquivalence (J : Subgroup (∀ i, (C i).G))
    (hJ : ∀ x, x ∈ J ↔ ∃ s, ∀ i, P.diagonal s i = (C i).multiplier (x i))
    (hs : Continuous P.scalar) : σ.similitudes ≃ₜ* J :=
  P.equivalence J hJ (P.matrix_embedding hs) (P.scalar_embedding hs)

end Langlands.Shimura.KottwitzLocal.SimilitudeProduct
