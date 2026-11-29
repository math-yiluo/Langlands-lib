import Langlands.Correspondence.HenniartLadicClasses
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Continuity of tensor products of ℓ-adic representations -/

noncomputable section

universe uG uV uW

namespace Langlands.Henniart.LocalNumerical

variable {G : Type uG} [Group G] [TopologicalSpace G] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The tensor product of two representations on finite-dimensional `ℚ̄_ℓ`-spaces that are
continuous for the module topologies on endomorphisms is continuous: `(A, B) ↦ A ⊗ B` is bilinear
on finite-dimensional spaces, hence continuous for the module topologies. -/
theorem continuous_tprod_moduleTopology {V : Type uV} {W : Type uW} [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (ρV : Representation E G V) (ρW : Representation E G W)
    (hV : @Continuous _ _ _ (moduleTopology E (Module.End E V)) ρV)
    (hW : @Continuous _ _ _ (moduleTopology E (Module.End E W)) ρW) :
    @Continuous _ _ _ (moduleTopology E (Module.End E (TensorProduct E V W))) (ρV.tprod ρW) := by
  let _ : TopologicalSpace (Module.End E V) := moduleTopology E (Module.End E V)
  let _ : TopologicalSpace (Module.End E W) := moduleTopology E (Module.End E W)
  let _ : TopologicalSpace (Module.End E (TensorProduct E V W)) :=
    moduleTopology E (Module.End E (TensorProduct E V W))
  have _ : IsModuleTopology E (Module.End E V) := ⟨rfl⟩
  have _ : IsModuleTopology E (Module.End E W) := ⟨rfl⟩
  have _ : IsModuleTopology E (Module.End E (TensorProduct E V W)) := ⟨rfl⟩
  have heq : (ρV.tprod ρW : G → Module.End E (TensorProduct E V W)) =
      (fun AB : Module.End E V × Module.End E W =>
        TensorProduct.mapBilinear (RingHom.id E) V W V W AB.1 AB.2) ∘ fun g => (ρV g, ρW g) := by
    funext g
    simp only [Function.comp_apply, TensorProduct.mapBilinear_apply, Representation.tprod_apply]
  rw [heq]
  exact (IsModuleTopology.continuous_bilinear_of_finite_left
    (TensorProduct.mapBilinear (RingHom.id E) V W V W)).comp (hV.prodMk hW)

/-- The tensor product of two continuous finite-dimensional `ℓ`-adic representations is
continuous. -/
theorem isLadicContinuous_tprod (V : FiniteRepresentation.{0, uG, uV} E G)
    (W : FiniteRepresentation.{0, uG, uW} E G) (hV : IsLadicContinuous ℓ V)
    (hW : IsLadicContinuous ℓ W) :
    IsLadicContinuous ℓ (FiniteRepresentation.of (V.representation.tprod W.representation)) :=
  continuous_tprod_moduleTopology ℓ V.representation W.representation hV hW

end Langlands.Henniart.LocalNumerical
