import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.FiniteDimensionalTensorHarishChandra
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.RealReductive.TensoringCenterImage

/-! # The finite center action on a tensor Harish-Chandra space -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping Langlands.Archimedean
open UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive

universe u v w

namespace HilbertRepresentation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
  (π : HilbertRepresentation.{v, u} G) (K : Subgroup G)

/-- A finite-dimensional tensor factor preserves admissibility for a subgroup. -/
theorem isAdmissible_tensorFiniteDimensional (hadm : IsAdmissibleLC π.action K) :
    IsAdmissibleLC (F.tensorFiniteDimensional π).action K :=
  isAdmissible_matrixTensorAction_of_continuous_inv F.finiteDimensionalMatrix π.action K
    (F.continuous_finiteDimensionalMatrix.comp (continuous_inv.comp continuous_subtype_val)) hadm

end HilbertRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- The center acts on the Harish-Chandra space by the lift of the Lie action. -/
abbrev harishChandraCenterAction (π : FrechetRepresentation.{v, w} G) :
    R.envelopingCenter →ₐ[ℂ] Module.End ℂ (harishChandraSpace R π) :=
  centerAction (lift ℂ (harishChandraLieAction R π))

/-- The center has finite-dimensional image on an admissible Harish-Chandra space that
is finitely generated over the enveloping algebra of a connected group. -/
theorem finiteDimensional_range_harishChandraCenterAction [ConnectedSpace G]
    (π : FrechetRepresentation.{v, w} G) (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : letI := representationModule (harishChandraLieAction R π)
      Module.Finite U (harishChandraSpace R π)) :
    FiniteDimensional ℂ (harishChandraCenterAction R π).range := by
  have hK : IsAdmissibleGKModule (harishChandraKAction R π) :=
    finiteDimensional_gkIntertwiners R π hadm fun _ _ => rfl
  have hZ (k : R.maximalCompact) (z : U) (hz : z ∈ R.envelopingCenter) :
      R.envelopingAdjoint (k : G) z = z :=
    innerTypeEnvelopingCenter 𝔸 G R R.isInnerType_of_connectedSpace k z hz
  refine finiteDimensional_range_centerAction _ hgen fun v => ?_
  let span := Submodule.span ℂ
    (Set.range fun z : R.envelopingCenter => lift ℂ (harishChandraLieAction R π) (z : U) v)
  have : FiniteDimensional ℂ span :=
    isEnvelopingCenterFinite_of_admissible R (isGKModule_harishChandra R π) hK hZ v
  refine Submodule.finiteDimensional_of_le (S₂ := span) ?_
  rintro _ ⟨z, rfl⟩
  exact Submodule.subset_span ⟨z, rfl⟩

private theorem map_envelopingAction_of_intertwines
    {L M N : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (α : L →ₗ⁅ℂ⁆ Module.End ℂ M)
    (β : L →ₗ⁅ℂ⁆ Module.End ℂ N) (f : M →ₗ[ℂ] N)
    (hf : ∀ X x, f (α X x) = β X (f x)) (a : UniversalEnvelopingAlgebra ℂ L) (x : M) :
    f (lift ℂ α a x) = lift ℂ β a (f x) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ L t = a := RingCon.mkₐ_surjective (α := ℂ) _ a
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    change f (lift ℂ α (ι ℂ X) x) = lift ℂ β (ι ℂ X) (f x)
    rw [lift_ι_apply, lift_ι_apply, hf]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | mul s t hs ht => simp only [map_mul, Module.End.mul_apply, hs, ht]

section Tensor

set_option backward.isDefEq.respectTransparency false

variable {R} {F π : HilbertRepresentation.{v, w} G}
  [FiniteDimensional ℂ F.Space]

local notation "V" => harishChandraSpace R π.toFrechet
local notation "W" => harishChandraSpace R F.toFrechet
local notation "T" => F.tensorFiniteDimensional π
local notation "H" => harishChandraSpace R (HilbertRepresentation.toFrechet T)
local notation "Q" => V ⊗[ℂ] W

variable {ρπ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}

variable (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
  (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
  (hadm : IsAdmissibleLC π.action R.maximalCompact)

include hπ hF hadm

/-- Finite generation for the enveloping action on the Harish-Chandra space of the
Hilbert tensor follows from finite generation of the original Harish-Chandra module. -/
theorem moduleFinite_tensorHarishChandra
    (hgen : letI := representationModule dπ; Module.Finite U V) :
    letI := representationModule (harishChandraLieAction R (T).toFrechet)
    Module.Finite U H := by
  let α := tensorLieAction dπ dF
  let β := harishChandraLieAction R (T).toFrechet
  have : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  have : FiniteDimensional ℂ W := FiniteDimensional.of_injective (W).subtype Subtype.val_injective
  let := representationModule α
  let := representationModule β
  have : Module.Finite U Q := moduleFinite_tensorLieAction dπ dF hgen
  let e := tensorHarishChandraEquiv hπ hF hadm
  let f : Q →ₗ[U] H :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun a t => map_envelopingAction_of_intertwines α β e.toLinearMap
        (tensorHarishChandraEquiv_lie hπ hF hadm) a t }
  exact Module.Finite.of_surjective f e.surjective

/-- On a connected group, the central action on the tensor Harish-Chandra module has
finite-dimensional image. -/
theorem finiteDimensional_range_tensorHarishChandraCenterAction [ConnectedSpace G]
    (hgen : letI := representationModule dπ; Module.Finite U V) :
    FiniteDimensional ℂ (harishChandraCenterAction R (T).toFrechet).range :=
  finiteDimensional_range_harishChandraCenterAction R (T).toFrechet
    (F.isAdmissible_tensorFiniteDimensional π R.maximalCompact hadm)
    (moduleFinite_tensorHarishChandra hπ hF hadm hgen)

end Tensor

end Langlands.RealReductive
