import Langlands.Algebra.BaseChangeCentralizerUnits
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Topology of scalar-extended unit centralizers -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped TensorProduct

namespace Langlands.CentralSimple

open Topology TensorProduct.AlgebraTensorModule

variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]
  (R : Type*) [CommRing R] [Algebra F R] [TopologicalSpace R]

/-- Scalar extension of a subalgebra inclusion is an embedding for the module topologies. -/
theorem isEmbedding_baseChange_subalgebra (S : Subalgebra F A)
    [TopologicalSpace (R ⊗[F] A)] [IsModuleTopology R (R ⊗[F] A)]
    [TopologicalSpace (R ⊗[F] S)] [IsModuleTopology R (R ⊗[F] S)] :
    IsEmbedding (Algebra.TensorProduct.map (AlgHom.id R R) S.val) := by
  let f := Algebra.TensorProduct.map (AlgHom.id R R) S.val
  let v := S.val.toLinearMap
  obtain ⟨w, hw⟩ := v.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hR : (w.baseChange R).comp f.toLinearMap = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r s
    change w.baseChange R (f (r ⊗ₜ[F] s)) = r ⊗ₜ[F] s
    rw [show f (r ⊗ₜ[F] s) = r ⊗ₜ[F] v s from rfl, LinearMap.baseChange_tmul]
    exact congrArg (fun z => r ⊗ₜ[F] z) (LinearMap.congr_fun hw s)
  have hLf : Function.LeftInverse (w.baseChange R) f := LinearMap.congr_fun hR
  have := IsModuleTopology.toContinuousAdd R (R ⊗[F] A)
  have := IsModuleTopology.toContinuousAdd R (R ⊗[F] S)
  exact hLf.isEmbedding (IsModuleTopology.continuous_of_linearMap (w.baseChange R))
    (IsModuleTopology.continuous_of_linearMap f.toLinearMap)

variable (a : Aˣ)

local notation "C" => Subalgebra.centralizer F (Set.singleton (Units.val a))

/-- The abstract scalar-extended unit centralizer is the actual ambient centralizer,
with the ambient subgroup topology. -/
def baseChangeElementCentralizerHomeomorph
    [TopologicalSpace (R ⊗[F] A)] [IsModuleTopology R (R ⊗[F] A)]
    [TopologicalSpace (R ⊗[F] C)] [IsModuleTopology R (R ⊗[F] C)] :
    (R ⊗[F] C)ˣ ≃ₜ* Subgroup.centralizer ({extendUnit R a} : Set (R ⊗[F] A)ˣ) := by
  let e := baseChangeElementCentralizerUnits (F := F) R a
  have h : IsEmbedding e := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    have he := isEmbedding_baseChange_subalgebra R C
    have hU := IsEmbedding.units_map
      (f := (Algebra.TensorProduct.map (AlgHom.id R R) (C).val).toMonoidHom) he
    have hf : (Subtype.val ∘ e) = Units.map
        (Algebra.TensorProduct.map (AlgHom.id R R) (C).val).toMonoidHom := by
      funext x
      exact baseChangeElementCentralizerUnits_val (F := F) R a x
    rwa [hf]
  let t := e.toEquiv.toHomeomorphOfIsInducing h.isInducing
  exact { e with continuous_toFun := t.continuous, continuous_invFun := t.symm.continuous }

end Langlands.CentralSimple
