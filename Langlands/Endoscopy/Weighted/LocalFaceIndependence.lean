import Langlands.Endoscopy.Weighted.CellTermEquiv
import Langlands.Endoscopy.Weighted.LocalFaceDescent
import Langlands.Endoscopy.Weighted.LocalFaceRestriction

/-! # Descent of the local weighted row to the interval of rational Levis -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie InvariantCut
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel actualDescentLieTop descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi

theorem exists_face_direction (A : C.invariantCut.Interval) :
    ∃ ν : cocharacterLattice C.P.torus, (C.direction ν).zeros = A.roots := by
  obtain ⟨z, hz, hr⟩ := A.cut
  obtain ⟨ν, hν⟩ := C.direction_bijective.surjective ⟨z, hz⟩
  exact ⟨ν, by rw [hν]; exact (Set.ext hr).symm⟩

/-- The two directions present the same subgroup of the ambient group scheme. -/
theorem exists_face_iso (h : C.Integral) (ν ξ : cocharacterLattice C.P.torus)
    (he : (C.direction ν).zeros = (C.direction ξ).zeros) :
    ∃ f : C.B.cellLevi (C.modelVector h ν) ≅ C.B.cellLevi (C.modelVector h ξ),
      f.hom ≫ C.B.cellLeviHom (C.modelVector h ξ) = C.B.cellLeviHom (C.modelVector h ν) := by
  have hc : Dynamic.centralizer (C.torusMap ν) = Dynamic.centralizer (C.torusMap ξ) :=
    le_antisymm (C.centralizer_le ν ξ he.le) (C.centralizer_le ξ ν he.ge)
  have hν := C.B.isRepresentedBy_cellLeviHom (C.modelVector h ν)
  have hξ := C.B.isRepresentedBy_cellLeviHom (C.modelVector h ξ)
  rw [C.generic_modelVector, hc] at hν
  rw [C.generic_modelVector] at hξ
  exact ⟨hν.isoOfIsRepresentedBy hξ, hν.isoOfIsRepresentedBy_hom_comp hξ⟩

end LocalLevi

namespace LocalLieFamily

variable {C} (U : LocalLieFamily C e) (h : C.Integral) (ν ξ : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (ht : S ⊆ (C.direction ξ).zeros)
    (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)

theorem faceTerm_eq (he : (C.direction ν).zeros = (C.direction ξ).zeros)
    (c : LeviClasses (U.y b)) :
    (U.faceRow h ν hs b).row.term (U.faceMeasures h ν hs b) c =
      (U.faceRow h ξ ht b).row.term (U.faceMeasures h ξ ht b) c := by
  obtain ⟨f, hf⟩ := C.exists_face_iso h ν ξ he
  obtain ⟨A⟩ := (U.exists_faceMeasures h ν hs b).choose_spec c
  obtain ⟨B⟩ := (U.exists_faceMeasures h ξ ht b).choose_spec c
  refine CellRow.term_eq_of_presentation f hf (U.facePoint_image h ν hs b c)
    (U.facePoint_image h ξ ht b c) ((U.measures b).ν c) A B ?_
  intro x y hxy
  rw [U.faceRow_weight, U.faceRow_weight, ← hxy]
  apply U.faceWeight_eq_of_mem h ν ξ hs he
  rw [← C.faceGroup_range ν h]
  exact ⟨x, rfl⟩

theorem faceLeviValue_eq (he : (C.direction ν).zeros = (C.direction ξ).zeros) :
    U.faceLeviValue h ν hs b χ = U.faceLeviValue h ξ ht b χ := by
  unfold faceLeviValue LieSumData.value lieClassSum
  refine Finset.sum_congr rfl fun c _ => ?_
  exact congrArg (χ c * ·) (U.faceTerm_eq h ν ξ hs ht b he c)

/-- Normalized local weighted class sums indexed by rational Levi root sets. -/
def localLeviValue (A : C.invariantCut.Interval) : ℂ :=
  U.faceLeviValue h (C.exists_face_direction A).choose
    (A.contains.trans (C.exists_face_direction A).choose_spec.ge) b χ

theorem faceLeviValue_eq_localLeviValue (A : C.invariantCut.Interval)
    (he : (C.direction ν).zeros = A.roots) :
    U.faceLeviValue h ν hs b χ = U.localLeviValue h b χ A :=
  U.faceLeviValue_eq h ν _ hs _ b χ (he.trans (C.exists_face_direction A).choose_spec.symm)

/-- Parabolic descent on every face of the local height block. -/
theorem localBlock_descends (hd : LeviDirections ρ S) (he : InvariantFrame ρ e) :
    (C.invariantCut.fixedRow hd he ⊤).Descends (U.localBlock b χ) (U.localLeviValue h b χ) := by
  apply (U.descends_iff_faceLeviValue h b χ hd he _).mpr
  exact fun τ hτ => U.faceLeviValue_eq_localLeviValue h τ hτ b χ _ rfl

end LocalLieFamily
end Langlands.Endoscopy.Weighted
