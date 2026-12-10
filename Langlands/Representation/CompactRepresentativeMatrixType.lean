import Langlands.Analysis.CompactGroupAverage
import Langlands.Representation.CompactRepresentativeWeights
import Langlands.Representation.Archimedean.GKModuleDensity

/-! # Matrix coordinates for finite left translation types -/

noncomputable section

open Langlands.Analysis
open scoped Matrix

set_option autoImplicit false

namespace Langlands.CompactRepresentativeWeights

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

omit [CompactSpace K] in
private theorem continuous_leftRegular_orbit (f : C(K, ℂ)) :
    Continuous (fun k : K => leftRegular k f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_fst.inv.mul continuous_snd)

/-- A continuous finite-dimensional matrix representation with an intertwiner
into the left regular representation and a vector mapping to `a`. -/
structure LeftRegularMatrixType (a : C(K, ℂ)) where
  dimension : ℕ
  action : K →* Matrix (Fin dimension) (Fin dimension) ℂ
  intoLeftRegular : (Fin dimension → ℂ) →ₗ[ℂ] C(K, ℂ)
  vector : Fin dimension → ℂ
  continuous_action : Continuous action
  intoLeftRegular_vector : intoLeftRegular vector = a
  intoLeftRegular_action : ∀ k v, intoLeftRegular (action k *ᵥ v) =
    leftRegular k (intoLeftRegular v)

/-- Matrix coordinates obtained from a basis of the finite span of left translates. -/
def leftRegularMatrixType {a : C(K, ℂ)} (ha : IsLeftFinite a) :
    LeftRegularMatrixType a := by
  let S := FiniteVectors.orbitSubrepresentation leftRegular a
  let V := S.toSubmodule
  let : FiniteDimensional ℂ V := ha
  let b := Module.finBasis ℂ V
  let hV : ∀ (k : K) (f : C(K, ℂ)), f ∈ V → leftRegular k f ∈ V :=
    fun k _ hf => S.apply_mem_toSubmodule k hf
  let σ := Archimedean.GKModuleDensity.matrixRep (ρ := leftRegular) V hV b
  let W := Archimedean.GKModuleDensity.inclusion V b
  let u := b.equivFun ⟨a, FiniteVectors.self_mem_orbitSpan leftRegular a⟩
  refine ⟨_, σ, W, u, ?_, ?_,
    Archimedean.GKModuleDensity.inclusion_mem (ρ := leftRegular) V hV b⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    let c (k : K) : V := ⟨leftRegular k (b j : C(K, ℂ)), hV k _ (b j).property⟩
    have hc : Continuous c := (continuous_leftRegular_orbit (b j : C(K, ℂ))).subtype_mk _
    have hcoord : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    change Continuous (fun k : K => σ k i j)
    simp only [σ, Archimedean.GKModuleDensity.matrixRep, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.toMatrix_apply]
    change Continuous (fun k : K => b.repr (c k) i)
    exact hcoord.comp hc
  · change ((b.equivFun.symm (b.equivFun ⟨a, _⟩) : V) : C(K, ℂ)) = a
    rw [LinearEquiv.symm_apply_apply]

/-- A left-finite weight is the image of a vector from a continuous matrix
representation under an intertwiner. -/
theorem exists_leftRegular_matrixType {a : C(K, ℂ)} (ha : IsLeftFinite a) :
    ∃ (d : ℕ) (σ : K →* Matrix (Fin d) (Fin d) ℂ) (W : (Fin d → ℂ) →ₗ[ℂ] C(K, ℂ))
      (u : Fin d → ℂ),
      Continuous σ ∧ W u = a ∧ ∀ k v, W (σ k *ᵥ v) = leftRegular k (W v) := by
  let M := leftRegularMatrixType ha
  exact ⟨M.dimension, M.action, M.intoLeftRegular, M.vector, M.continuous_action,
    M.intoLeftRegular_vector, M.intoLeftRegular_action⟩

end Langlands.CompactRepresentativeWeights
