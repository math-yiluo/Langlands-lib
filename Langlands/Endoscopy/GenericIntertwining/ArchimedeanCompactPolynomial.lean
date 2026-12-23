import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviEvaluation
import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.RealReductive.VoganHomDifferential
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Polynomial identities on compact types in a Hom representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.Archimedean Module _root_.Polynomial
open Langlands.Representation (HasContinuousFiniteOrbits)
open scoped TensorProduct

variable {K U E V : Type*} [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V]

/-- Uncurrying an equivariant map into a Hom representation. -/
def uncurryIntertwiner (η : Representation ℂ K U) (ε : Representation ℂ K E)
    (ρ : Representation ℂ K V) :
    η.IntertwiningMap (ε.linHom ρ) →ₗ[ℂ] (η.tprod ε).IntertwiningMap ρ where
  toFun F := LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (TensorProduct.lift F.toLinearMap) fun k z => by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u e =>
        rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
          TensorProduct.lift.tmul, Representation.IntertwiningMap.toLinearMap_apply,
          Representation.IntertwiningMap.isIntertwining, Representation.linHom_apply]
        change ρ k (F u (ε k⁻¹ (ε k e))) = ρ k (F u e)
        rw [Representation.inv_self_apply]
  map_add' _ _ := Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)
  map_smul' _ _ := Representation.IntertwiningMap.ext (TensorProduct.ext' fun _ _ => rfl)

theorem uncurryIntertwiner_injective (η : Representation ℂ K U) (ε : Representation ℂ K E)
    (ρ : Representation ℂ K V) : Function.Injective (uncurryIntertwiner η ε ρ) := by
  intro F G h
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun u => LinearMap.ext fun e => ?_)
  exact congrArg (fun A : (η.tprod ε).IntertwiningMap ρ => A (u ⊗ₜ[ℂ] e)) h

/-- The same polynomial works on the images of all intertwiners from `η`. -/
theorem exists_monic_of_finite_intertwiners (η : Representation ℂ K U)
    (ρ : Representation ℂ K V) [FiniteDimensional ℂ (η.IntertwiningMap ρ)]
    (T : End ℂ V) (hT : ∀ k v, T (ρ k v) = ρ k (T v)) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ (F : η.IntertwiningMap ρ) (u : U), aeval T p (F u) = 0 := by
  let A := LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ T hT
  let C : End ℂ (η.IntertwiningMap ρ) :=
    { toFun := fun F => A.comp F
      map_add' := fun F G => Representation.IntertwiningMap.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c F => Representation.IntertwiningMap.ext (LinearMap.comp_smul _ _ _) }
  refine ⟨C.charpoly, C.charpoly_monic, fun F u => ?_⟩
  let L : η.IntertwiningMap ρ →ₗ[ℂ] V :=
    { toFun := fun G => G u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change aeval T C.charpoly (L F) = 0
  rw [← map_aeval_apply_of_intertwines L C T (fun _ => rfl), LinearMap.aeval_self_charpoly,
    LinearMap.zero_apply, map_zero]

variable [TopologicalSpace K] [ContinuousInv K] [FiniteDimensional ℂ U] [FiniteDimensional ℂ E]

/-- Admissibility bounds the action of an equivariant operator on maps into any
fixed finite-dimensional continuous subrepresentation. -/
theorem exists_monic_on_linHom (η : Representation ℂ K U) (ε : Representation ℂ K E)
    (ρ : Representation ℂ K V) (hη : HasContinuousFiniteOrbits η)
    (hε : HasContinuousFiniteOrbits ε) (hρ : IsAdmissibleGKModule ρ)
    (L : U →ₗ[ℂ] V) (hL : ∀ k u, L (η k u) = ρ k (L u))
    (T : End ℂ (E →ₗ[ℂ] V)) (hT : ∀ k f, T (ε.linHom ρ k f) = ε.linHom ρ k (T f)) :
    ∃ p : ℂ[X], p.Monic ∧ ∀ f : E →ₗ[ℂ] U, aeval T p (L.comp f) = 0 := by
  let κ := ε.linHom η
  have hf (f : E →ₗ[ℂ] U) : Langlands.FiniteVectors.IsFiniteVector κ f := by
    unfold Langlands.FiniteVectors.IsFiniteVector
    infer_instance
  have hκ : HasContinuousFiniteOrbits κ :=
    ⟨hf, fun f => Langlands.FiniteVectors.continuous_linHom hε hη (hf f)⟩
  have := finiteDimensional_intertwiningMap_of_isAdmissible (κ.tprod ε) ρ (hκ.tprod hε).2 hρ
  have := Module.Finite.of_injective (uncurryIntertwiner κ ε ρ) (uncurryIntertwiner_injective κ ε ρ)
  obtain ⟨p, hp, h⟩ := exists_monic_of_finite_intertwiners κ (ε.linHom ρ) T hT
  let B : (E →ₗ[ℂ] U) →ₗ[ℂ] (E →ₗ[ℂ] V) :=
    { toFun := fun f => L.comp f
      map_add' := fun _ _ => LinearMap.comp_add _ _ _
      map_smul' := fun _ _ => LinearMap.comp_smul _ _ _ }
  have hB (k : K) (f : E →ₗ[ℂ] U) : B (κ k f) = ε.linHom ρ k (B f) :=
    LinearMap.ext fun e => hL k (f (ε k⁻¹ e))
  exact ⟨p, hp, h (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ B hB)⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
