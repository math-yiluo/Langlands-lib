import Langlands.GroupScheme.SimplyConnected.OuterTypeAUnitaryAlgebraReduction
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleProof
import Langlands.GroupScheme.SimplyConnected.MiddleExteriorAbsolute
import Langlands.GroupScheme.SimplyConnected.NumberedExteriorWeightBaseChange
import Langlands.GroupScheme.Reductive.TitsObstructionSimplyConnected

/-! # A unitary chart computing the middle Tits obstruction of odd type A -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.OuterTypeAUnitaryAlgebra

open SpecialLinearTitsCocycle OuterTypeAUnitarySplit
open Langlands.LinearAlgebra

variable {K : Type u} [Field K]

/-- A finite Galois unitary chart that gives both the group and a prescribed
Brauer class through the discriminant of the same unitary algebra. -/
structure MiddleUnitaryChart (G : GroupScheme (Spec (CommRingCat.of K))) (m : ℕ)
    (β : BrauerGroup.{u, u} K) where
  L : Type u
  [fieldL : Field L]
  [algebraL : Algebra K L]
  [finiteL : FiniteDimensional K L]
  [galoisL : IsGalois K L]
  F : IntermediateField K L
  [quadraticF : Algebra.IsQuadraticExtension K F]
  cocycle : UnitaryTwistedChart.Cocycle F (Fin (2 * (m + 1)))
  groupIso : UnitaryAlgebra.groupScheme F cocycle.involution ≅ G
  class_eq : β = cocycle.chartDiscriminantClass

attribute [instance] MiddleUnitaryChart.fieldL MiddleUnitaryChart.algebraL
  MiddleUnitaryChart.finiteL MiddleUnitaryChart.galoisL MiddleUnitaryChart.quadraticF

variable {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : TitsIndexData G} {m : ℕ}
  (e : d.Vertex ≃ Fin (2 * m + 1))

/-- For an outer simply connected group of type `A_(2m+1)`, one finite Galois
chart presents the group as special unitary and computes the Tits obstruction
at its star-fixed middle fundamental character. -/
theorem exists_middleUnitaryChart (hsc : IsSimplyConnected G)
    (hA : ∀ a b, d.cartan a b = CartanMatrix.A (2 * m + 1) (e a) (e b))
    (houter : ¬ d.StarIsTrivial) (w : d.pinning.starFixedWeights)
    (hw : w.val = d.absoluteFundamentalCharacter hsc (e.symm ⟨m, by omega⟩)) :
    Nonempty (MiddleUnitaryChart G m (d.pinning.titsObstruction hsc w)) := by
  classical
  obtain ⟨p⟩ := exists_presentation (d := d) (e := e) hsc hA
  let hAut := SpecialLinearTorusAutomorphism.specialLinearTorusAutomorphism
  let E := p.localIso
  let x := p.discrepancyMatrices hAut
  let ι₀ := p.embedding
  have hshape : HasStarDiscrepancy E d ι₀ x := by
    intro σ τ hτ
    have h := p.hasTitsMatrixFormulas_discrepancyMatrices hAut σ τ hτ
    exact ⟨fun hfix => hasInnerDiscrepancy_of_matrix E fun Z a g => (h Z a g).1 hfix,
      fun hmove => hasOuterDiscrepancy_of_matrix E fun Z a g => (h Z a g).2 hmove⟩
  have hstar := d.starImagePair_of_A e hA houter
  have := hstar.isQuadraticExtension
  have := hstar.isGalois
  have hle := hshape.starField_le_cover E d hstar.two_le
  let f := starFieldToCover d ι₀ hle
  let F : IntermediateField K p.L := f.fieldRange
  have : Algebra.IsQuadraticExtension K F :=
    ⟨(f.equivFieldRange.toLinearEquiv.finrank_eq).symm.trans hstar.finrank_starField⟩
  have hfix (σ : p.L ≃ₐ[K] p.L) :
      σ ∈ F.fixingSubgroup ↔ ∀ z : d.starField, σ (f z) = f z := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h z
      exact h (f z) ⟨z, rfl⟩
    · rintro h y ⟨z, rfl⟩
      exact h z
  have hI : ∀ σ ∈ F.fixingSubgroup, HasInnerDiscrepancy E σ (x σ) := fun σ hσ =>
    hshape.inner_of_fixes_starField d ι₀ hle E σ ((hfix σ).mp hσ)
  have hO : ∀ σ ∉ F.fixingSubgroup, HasOuterDiscrepancy E σ (x σ) := by
    intro σ hσ
    apply hshape.outer_of_not_fixes_starField d ι₀ hle E σ
    by_contra! h
    exact hσ ((hfix σ).mpr h)
  have hH : F.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have hcyc := isTwistedProjectiveCocycle_of_discrepancy E hH hI hO
  obtain ⟨r, hr⟩ : ∃ r, r ∉ F.fixingSubgroup := by
    by_contra! h
    have htop : F.fixingSubgroup = ⊤ := eq_top_iff.mpr fun r _ => h r
    rw [htop, Subgroup.index_top] at hH
    exact absurd hH (by norm_num)
  let c : UnitaryTwistedChart.Cocycle F (Fin (2 * (m + 1))) := ⟨x, hH, hcyc.1, hcyc.2, r, hr⟩
  have hIm : ∀ σ ∈ F.fixingSubgroup, IsInnerMatrixFormula E σ (c.x σ) := fun σ hσ =>
    isInnerMatrixFormula_of_hasInnerDiscrepancy E (hI σ hσ)
  have hOm : ∀ σ ∉ F.fixingSubgroup, IsOuterMatrixFormula E σ (c.x σ) := fun σ hσ =>
    isOuterMatrixFormula_of_hasOuterDiscrepancy E (hO σ hσ)
  refine ⟨{
    L := p.L
    F := F
    cocycle := c
    groupIso := descendedIso c E hIm hOm
    class_eq := ?_ }⟩
  let a : Fin (2 * m + 1) := ⟨m, by omega⟩
  let : Algebra p.L (SeparableClosure K) := p.embedding.toRingHom.toAlgebra
  let : IsScalarTower K p.L (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq (fun k => (p.embedding.commutes k).symm)
  have h := p.absoluteExterior_fundamentalWeight hsc a
  dsimp only at h
  rw [← hw] at h
  rw [GaloisPinningData.titsObstruction_apply]
  exact titsObstructionValue_middleExterior (M := SeparableClosure K) (m := m) E c d.pinning hI hO
    (d.pinning.corootSpan_eq_top_of_simplyConnected hsc)
    (d.pinning.isStarFixedWeight_of_mem_starFixedWeights w.prop) h.1 h.2

end Langlands.GroupScheme.OuterTypeAUnitaryAlgebra
