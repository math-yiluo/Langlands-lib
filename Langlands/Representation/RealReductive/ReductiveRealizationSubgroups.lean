import Langlands.Representation.RealReductive.ReductiveRealizationEquiv
import Langlands.Representation.RealReductive.CompactCartan

/-! # Subgroups and Lie algebras under equivalences of linear realizations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.LinearLieGroup

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (e : G ≃ₜ* H)

private def subgroupEquiv {U : Subgroup G} {V : Subgroup H} (he : ∀ g, e g ∈ V ↔ g ∈ U) :
    U ≃ₜ* V where
  toFun g := ⟨e g, (he g).mpr g.property⟩
  invFun h := ⟨e.symm h, (he (e.symm h)).mp (by simpa only [e.apply_symm_apply] using h.property)⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g)
  right_inv h := Subtype.ext (e.apply_symm_apply h)
  map_mul' g h := Subtype.ext (map_mul e (g : G) (h : G))
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem mem_connectedComponentOfOne_map (g : G) (hg : g ∈ Subgroup.connectedComponentOfOne G) :
    e g ∈ Subgroup.connectedComponentOfOne H := by
  have h := e.continuous.mapsTo_connectedComponent (1 : G) hg
  change e g ∈ connectedComponent (e 1) at h
  change e g ∈ connectedComponent (1 : H)
  simpa only [map_one] using h

/-- A topological group equivalence restricts to its identity components. -/
def identityComponentEquivOfContinuousMulEquiv :
    Subgroup.connectedComponentOfOne G ≃ₜ* Subgroup.connectedComponentOfOne H :=
  subgroupEquiv e fun g =>
    ⟨fun h => by
      simpa only [e.symm_apply_apply] using mem_connectedComponentOfOne_map e.symm (e g) h,
      mem_connectedComponentOfOne_map e g⟩

@[simp] theorem coe_identityComponentEquivOfContinuousMulEquiv (g : Subgroup.connectedComponentOfOne G) :
    ((identityComponentEquivOfContinuousMulEquiv e g) : H) = e g :=
  rfl

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  (R : RealReductiveGroup 𝔸 G) (S : RealReductiveGroup 𝔸 H)
  (he : ∀ g, S.toUnits (e g) = R.toUnits g)

include he

/-- The equivalence on identity components preserves their induced linear realizations. -/
theorem identityComponent_toUnits_equiv (g : Subgroup.connectedComponentOfOne G) :
    S.identityComponent.toUnits (identityComponentEquivOfContinuousMulEquiv e g) =
      R.identityComponent.toUnits g :=
  he g

/-- An equivalence preserving the realization and its dagger restricts to the subgroups fixed
by the Cartan involutions. -/
def maximalCompactEquivOfToUnitsEquiv (hD : R.dagger = S.dagger) :
    R.maximalCompact ≃ₜ* S.maximalCompact :=
  subgroupEquiv e fun g => by
    rw [S.mem_maximalCompact_iff_dagger_mul_self, R.mem_maximalCompact_iff_dagger_mul_self, he, hD]

@[simp] theorem coe_maximalCompactEquivOfToUnitsEquiv (hD : R.dagger = S.dagger) (k : R.maximalCompact) :
    ((R.maximalCompactEquivOfToUnitsEquiv e S he hD k) : H) = e k :=
  rfl

/-- The Lie bracket is preserved by the identification of the realized Lie algebras. -/
def lieAlgEquivOfToUnitsEquiv : R.lieAlgebra ≃ₗ⁅ℝ⁆ S.lieAlgebra :=
  { R.lieEquivOfToUnitsEquiv S e he with map_lie' := rfl }

theorem lieAlgEquivOfToUnitsEquiv_adjoint (g : G) (X : R.lieAlgebra) :
    R.lieAlgEquivOfToUnitsEquiv e S he (R.adjoint g X) =
      S.adjoint (e g) (R.lieAlgEquivOfToUnitsEquiv e S he X) := by
  apply Subtype.ext
  change ((R.adjoint g X : R.lieAlgebra) : 𝔸) =
    ((S.adjoint (e g) (R.lieAlgEquivOfToUnitsEquiv e S he X) : S.lieAlgebra) : 𝔸)
  rw [coe_adjoint_apply, coe_adjoint_apply, he]
  rfl

theorem exp_lieAlgEquivOfToUnitsEquiv (X : R.lieAlgebra) :
    S.exp (R.lieAlgEquivOfToUnitsEquiv e S he X) = e (R.exp X) := by
  apply S.toUnits_injective
  rw [he, S.toUnits_exp, R.toUnits_exp]
  rfl

end Langlands.RealReductive.RealReductiveGroup
