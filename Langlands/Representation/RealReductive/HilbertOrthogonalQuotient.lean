import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Representation.Archimedean.SmoothInvariantSubspace
import Langlands.Representation.RealReductive.Representation

/-! # Closed invariant subspaces and their orthogonal Hilbert quotients -/

noncomputable section

open Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.HilbertRepresentation

universe v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  (V : HilbertRepresentation.{v, w} G) (S : Submodule ℂ V.Space) [CompleteSpace S]
  (hS : ∀ g x, x ∈ S → V.action g x ∈ S)

/-- The Hilbert representation on a closed invariant subspace. -/
def invariantSubspace : HilbertRepresentation.{v, w} G where
  Space := S
  action := SmoothInvariantSubspace.restriction V.action S hS
  continuous_action :=
    SmoothInvariantSubspace.isContinuousRepresentation_restriction V.action S hS V.continuous_action

@[simp]
theorem invariantSubspace_action_coe (g : G) (x : S) :
    S.subtype ((V.invariantSubspace S hS).action g x) = V.action g x := rfl

theorem invariantSubspace_action_eq_compression (g : G) :
    (V.invariantSubspace S hS).action g = orthogonalCompression S (V.action g) := by
  ext x
  apply Subtype.ext
  exact (subtype_orthogonalCompression_apply S (V.action g) (fun y => hS g y y.property) x).symm

/-- The Hilbert quotient by `S`, realized by compressing the action to `Sᗮ`. -/
def orthogonalQuotient : HilbertRepresentation.{v, w} G where
  Space := Sᗮ
  action :=
    { toFun := fun g => orthogonalCompression Sᗮ (V.action g)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        change Sᗮ.orthogonalProjectionOnto (V.action 1 (x : V.Space)) = x
        rw [map_one, one_apply_eq_self]
        exact Sᗮ.orthogonalProjectionOnto_mem_subspace_eq_self x
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro x
        change Sᗮ.orthogonalProjectionOnto (V.action (g * h) (x : V.Space)) =
          orthogonalCompression Sᗮ (V.action g)
            (Sᗮ.orthogonalProjectionOnto (V.action h (x : V.Space)))
        rw [map_mul, mul_apply_eq_comp]
        exact orthogonalProjectionOnto_comp_eq_compression S (V.action g)
          (fun y => hS g y y.property) _ }
  continuous_action :=
    Sᗮ.orthogonalProjectionOnto.continuous.comp
      (V.continuous_action.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

@[simp]
theorem orthogonalQuotient_action (g : G) :
    (V.orthogonalQuotient S hS).action g = orthogonalCompression Sᗮ (V.action g) := rfl

theorem orthogonalQuotient_projection_intertwines (g : G) (x : V.Space) :
    Sᗮ.orthogonalProjectionOnto (V.action g x) =
      (V.orthogonalQuotient S hS).action g (Sᗮ.orthogonalProjectionOnto x) :=
  orthogonalProjectionOnto_comp_eq_compression S (V.action g) (fun y => hS g y y.property) x

theorem orthogonalQuotient_projection_ker :
    Sᗮ.orthogonalProjectionOnto.ker = S := by
  rw [Submodule.ker_orthogonalProjectionOnto, Submodule.orthogonal_orthogonal]

/-- Admissibility passes to a closed invariant Hilbert subspace. -/
theorem isAdmissibleLC_invariantSubspace (K : Subgroup G)
    (hadm : IsAdmissibleLC V.action K) : IsAdmissibleLC (V.invariantSubspace S hS).action K := by
  intro d τ hτ
  change FiniteDimensional ℂ (intertwiners (V.invariantSubspace S hS).action K d τ)
  let : FiniteDimensional ℂ (intertwiners V.action K d τ) := hadm d τ hτ
  let lift : intertwiners (V.invariantSubspace S hS).action K d τ →ₗ[ℂ]
      intertwiners V.action K d τ :=
    { toFun := fun T => ⟨S.subtype.comp T.val, fun k y => congrArg Subtype.val (T.property k y)⟩
      map_add' := fun T U => by
        apply Subtype.ext
        apply LinearMap.ext
        intro y
        exact map_add S.subtype (T.val y) (U.val y)
      map_smul' := fun c T => by
        apply Subtype.ext
        apply LinearMap.ext
        intro y
        exact map_smul S.subtype c (T.val y) }
  exact FiniteDimensional.of_injective lift fun T U h => by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    exact Subtype.val_injective (congrArg (fun A : intertwiners V.action K d τ => A.val y) h)

end Langlands.RealReductive.HilbertRepresentation
