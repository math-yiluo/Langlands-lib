import Langlands.Representation.CuspidalInduction.CompactInductionStatement
import Langlands.Geometry.Building.CharacterMoyPrasadBuildingTopologyProof
import Langlands.Geometry.Building.KPCharacterMoyPrasadDescentProof

/-! Direct specialization of the two geometric-character statements. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology RootMotion RootMotion.Actual
attribute [local instance] affineSource pointTopology OrdinaryDepth.extendedAffine
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

theorem characterFiltration (D : KPBuildingDatum G) (d : D.SatisfiesGroupAxioms) :
    CharacterGroups D := by
  let P := D.base
  have a : P.SatisfiesApartmentAxioms := d.affineRootSystem.apartmentAxioms
  have data := characterMoyPrasadBuildingTopology F G P a
  let L : KP.Filtration P := {
    Z := P.characterCentralizerFiltration a
    J := P.characterMoyPrasad a
    K := P.characterMoyPrasadPlus a
    law := P.characterMoyPrasad_apartmentMap a
    move := fun g x r => MovesGroup.of_map (P.characterMoyPrasad_smul a g x r).symm
    mem := fun x => (data x).1.mem_plus
    left := fun x => (data x).1.left_const
    right := fun x => (data x).1.right_const
    compact := fun x => (data x).1.isCompactPlus
    isOpen := fun x => (data x).1.isOpenPlus
    basis := fun x => (data x).1.basisPlus }
  refine ⟨L,P.characterCentralizerFiltration_axioms a,P.characterCentralizerFiltration_doubleRoot a,
    P.characterCentralizerFiltration_isOpen a,?_,
    ⟨P.unramifiedApartmentLift.1,⟨P.unramifiedApartmentLift.2⟩⟩,
    fun t B x r => (characterMoyPrasadDescent F G P a t B x r).1⟩
  intro y
  obtain ⟨M,Q,red,zero,plus,_⟩ := (data y).2.2
  exact ⟨M,Q,red,zero,plus⟩

end CuspidalInduction
