import Langlands.Representation.CuspidalInduction.KPBasis
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation

/-! Integral periods in the reduced building. The uniformizer has
positive order one and its image translates by the negative cocharacter. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace Langlands.BruhatTits Langlands.Plancherel
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G)

def latticeLift (m : cocharacterLattice P.S) : rationalPoints P.centralizer.Z :=
  rationalPoints.map P.centralizer.s
    (CocharacterUniformizer.latticeSection F P.S (Multiplicative.ofAdd m))

theorem lattice_order (m : cocharacterLattice P.S) (χ : rationalCharacters P.centralizer.Z) :
    (rationalCharacterValuation _ (latticeLift P m)).toAdd χ =
      latticePairing P.S (Cartan.characterRestriction P.centralizer.s χ) m := by
  have h := CocharacterUniformizer.rationalCharacterValuation_latticeSection F P.S
    ((rationalCharacters.equivCharacterLattice P.S) (characterRestrict P.centralizer.s χ)) m
  rw [AddEquiv.symm_apply_apply,rationalCharacterValuation_apply,
    rationalCharacterEval_characterRestrict] at h
  rw [rationalCharacterValuation_apply]
  exact h

theorem lattice_translation (m : cocharacterLattice P.S) :
    (P.translation (latticeLift P m)).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] m := by
  apply P.centralizer.bijective.injective
  apply AddMonoidHom.ext
  intro χ
  rw [Cartan.restrictionEvaluation_apply,Cartan.restrictionEvaluation_apply]
  change eval _ _ (centralizerTranslation P.centralizer.s P.centralizer.bijective (latticeLift P m)).toAdd = _
  rw [eval_centralizerTranslation,lattice_order,eval_tmul,neg_one_mul]

theorem compact_cube :
    ∃ (I : Type u) (_ : Finite I) (b : Module.Basis I ℤ (cocharacterLattice P.S))
      (o : P.Apartment), ∀ x : P.ReducedBuilding, ∃ (g : rationalPoints G) (r : Cube I),
        g • x = P.apartmentMap (coordPoint b (rootAnnihilator P.i).mkQ o (coord r)) := by
  obtain ⟨I,inst,⟨b⟩⟩ := lattice_basis P
  let _ := inst
  let o := Classical.arbitrary P.Apartment
  refine ⟨I,inst,b,o,compact_representatives b _ o P.apartmentMap
    (rootAnnihilator P.i).mkQ_surjective ?_ (kp_periods (P := P)
      (fun m => ⟨_,lattice_translation P m⟩))⟩
  intro x
  obtain ⟨g,y,rfl⟩ := P.exists_smul_apartmentMap x
  exact ⟨g⁻¹,y,inv_smul_smul _ _⟩

end CuspidalInduction
