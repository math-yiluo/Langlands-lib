import Langlands.Endoscopy.EllipticSL2.Regularity
import Langlands.Endoscopy.EllipticSL2.Genuine
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Topology of the auxiliary torus of elliptic SL₂ -/

noncomputable section

open Topology Filter Langlands.LocalClassField
open scoped MatrixGroups QuadraticAlgebra

namespace Langlands.Endoscopy.EllipticSL2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [NontriviallyNormedField F]

/-- The topology of the quadratic algebra as a two-dimensional vector space. -/
@[instance_reducible] def extensionTopology (d : F) : TopologicalSpace (Extension d) :=
  moduleTopology F (Extension d)

attribute [local instance] extensionTopology

theorem extension_moduleTopology (d : F) : IsModuleTopology F (Extension d) := ⟨rfl⟩

attribute [local instance] extension_moduleTopology

theorem extension_ring (d : F) : IsTopologicalRing (Extension d) :=
  IsModuleTopology.isTopologicalRing F _

attribute [local instance] extension_ring

/-- Real and imaginary coordinates give the product topology. -/
def extensionCoordinates (d : F) : Extension d ≃ₜ (Fin 2 → F) where
  toEquiv := (QuadraticAlgebra.linearEquivTuple d 0).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (QuadraticAlgebra.linearEquivTuple d 0).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap
    (QuadraticAlgebra.linearEquivTuple d 0).symm.toLinearMap

theorem extension_t2 (d : F) : T2Space (Extension d) :=
  (extensionCoordinates d).isEmbedding.t2Space

attribute [local instance] extension_t2

theorem extension_star_continuous (d : F) : Continuous (star : Extension d → Extension d) := by
  let s : Extension d →ₗ[F] Extension d :=
    { toFun := star
      map_add' := star_add
      map_smul' := by intro x y; ext <;> simp [mul_neg] }
  exact IsModuleTopology.continuous_of_linearMap s

theorem extension_units_star_continuous (d : F) :
    Continuous (star : (Extension d)ˣ → (Extension d)ˣ) := by
  rw [Units.continuous_iff]
  exact ⟨(extension_star_continuous d).comp Units.continuous_val,
    (extension_star_continuous d).comp Units.continuous_coe_inv⟩

variable [ProperSpace F]

theorem extension_units_sigmaCompact (d : F) : SigmaCompactSpace (Extension d)ˣ := by
  have : SigmaCompactSpace (Extension d) :=
    (extensionCoordinates d).isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace (Extension d)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

theorem scalarUnits_isClosedEmbedding (d : F) : IsClosedEmbedding (scalarUnits d) := by
  apply IsClosedEmbedding.units_map
  exact LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap F (Extension d))
    (LinearMap.ker_eq_bot.mpr (algebraMap F (Extension d)).injective)

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_t2 torus_compact

theorem torus_val_continuous (d : F) : Continuous (fun z : Torus d => z.val) := by
  have hc : Continuous (fun z : Torus d => z.val.val) := by
    have he := LinearMap.isClosedEmbedding_of_injective (f := (matrix d).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (matrix_injective d))
    rw [he.isInducing.continuous_iff]
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
      (embed_isEmbedding d).continuous
  exact Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩

variable (d : F) [Fact (¬ IsSquare d)]

/-- The topology induced by the matrix embedding agrees with the subspace topology
from the quadratic algebra units. -/
theorem torus_val_isClosedEmbedding : IsClosedEmbedding (fun z : Torus d => z.val) :=
  (torus_val_continuous d).isClosedEmbedding Subtype.val_injective

theorem hilbertMap_continuous : Continuous (hilbertMap d) := by
  rw [(torus_val_isClosedEmbedding d).isInducing.continuous_iff]
  exact continuous_id.div' (extension_units_star_continuous d)

variable [CharZero F]

theorem hilbertMap_isOpenMap : IsOpenMap (hilbertMap d) := by
  have := extension_units_sigmaCompact d
  exact (hilbertMap d).isOpenMap_of_sigmaCompact hilbertMap_surjective (hilbertMap_continuous d)

theorem hilbertMap_isQuotientMap : IsQuotientMap (hilbertMap d) :=
  (hilbertMap_isOpenMap d).isQuotientMap (hilbertMap_continuous d) hilbertMap_surjective

/-- A compact set of representatives suffices for the entire auxiliary quotient. -/
theorem exists_compact_hilbertMap :
    ∃ C : Set (Extension d)ˣ, IsCompact C ∧ hilbertMap d '' C = Set.univ := by
  have : LocallyCompactSpace (Extension d) :=
    (extensionCoordinates d).isClosedEmbedding.locallyCompactSpace
  choose C hC hn using (fun x : (Extension d)ˣ => exists_compact_mem_nhds x)
  have h : (Set.univ : Set (Torus d)) ⊆ ⋃ x, hilbertMap d '' interior (C x) := by
    intro z _
    obtain ⟨x, rfl⟩ := hilbertMap_surjective z
    exact Set.mem_iUnion.mpr ⟨x, x, mem_interior_iff_mem_nhds.mpr (hn x), rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => hilbertMap_isOpenMap d _ (isOpen_interior (s := C x))) h
  refine ⟨⋃ x ∈ s, C x, s.finite_toSet.isCompact_biUnion (fun i _ => hC i),
    Set.eq_univ_of_forall fun z => ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact ⟨y, Set.mem_iUnion₂.mpr ⟨x, hx, interior_subset hy⟩, rfl⟩

variable {d}

theorem normSubgroup_isClosed (hl : LocalClasses d) : IsClosed (normSubgroup d : Set Fˣ) := by
  have h : Continuous (fun x : Fˣ => normWeight d (x : F)) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (continuousAt_const (y := normWeight d (x : F))).congr_of_eventuallyEq
    exact Units.continuous_val.continuousAt.eventually (normWeight_eventually_eq hl x.ne_zero)
  have he : (normSubgroup d : Set Fˣ) = (fun x : Fˣ => normWeight d (x : F)) ⁻¹' {1} := by
    ext x
    change x ∈ normSubgroup d ↔ normWeight d (x : F) = 1
    rw [normWeight_unit, normSign]
    unfold normSubgroup
    split <;> norm_num [*]
  rw [he]
  exact isClosed_singleton.preimage h

theorem scalarNorms_isClosed (hl : LocalClasses d) : IsClosed (scalarNorms d : Set (Extension d)ˣ) :=
  (scalarUnits_isClosedEmbedding d).isClosedMap _ (normSubgroup_isClosed hl)

end Langlands.Endoscopy.EllipticSL2
