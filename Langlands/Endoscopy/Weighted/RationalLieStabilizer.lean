import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Rational points of a Lie-element centralizer -/

namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry MulAction
open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u

/-- On rational sections, the scheme centralizer cuts out the stabilizer of the
adjoint action on the tangent kernel. -/
theorem stabilizer_eq_elementCentralizer {F : Type u} [Field F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] (x : Space G) :
    stabilizer (rationalPoints G) x =
      (Lie.elementCentralizer G x.toMul).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
  apply Subgroup.ext
  intro g
  have hx : lieKernelMapLinear G (Algebra.ofId F F) x = x :=
    congrArg Additive.ofMul (lieKernelMap_id G x.toMul)
  have h := Lie.mem_elementCentralizer_adjoint_iff G x.toMul (AffineWeil.sectionsCoeffEquiv F G g)
  erw [hx] at h
  refine h.symm.trans ?_
  let C := Lie.elementCentralizer G x.toMul
  constructor
  · intro hg
    have h' := C.comp_mem (ringTestSelfIso F).inv hg
    change (ringTestSelfIso F).inv ≫ (ringTestSelfIso F).hom ≫ g ∈ C.carrier _ at h'
    rwa [Iso.inv_hom_id_assoc] at h'
  · exact fun hg => C.comp_mem (ringTestSelfIso F).hom hg

/-- Rational Lie stabilizers are closed, and every closed representative of the
centralizer maps homeomorphically onto the stabilizer by its own point map. -/
theorem stabilizerStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] :
    StabilizerStatement G := by
  intro x
  rw [stabilizer_eq_elementCentralizer G x]
  constructor
  · obtain ⟨J, j, hrep, hj⟩ := Lie.elementCentralizer_isClosedRepresentable G x.toMul
    exact isClosed_rationalPoint_subgroup F _ j hrep hj
  · intro J _ j hj hrep
    exact ⟨rationalPointSubgroupHomeomorph F _ j hrep hj, fun _ => rfl⟩

end Langlands.Endoscopy.Weighted.RationalLie
