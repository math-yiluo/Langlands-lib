import Langlands.Endoscopy.Rigid.ReductiveCocenter
import Langlands.GroupScheme.SimplyConnected.CommutativeDerivedCoverConstruction
import Langlands.GroupScheme.Reductive.PerfectFieldSemisimpleRadicalProof

/-! # The identity cocenter of a torus object -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.TorusObject.IsValid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : TorusObject F} (hT : T.IsValid K)

/-- On a torus object both cocenter maps may be taken to be identities,
even with the chosen derived subgroup of the source. -/
def identityCocenter : ReductiveObject.Cocenter hT.reductiveObject := by
  have hd := hT.reductiveObject_valid.cover.isDerivedSubgroup
  have := hT.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hT.isTorus_bar.isConnectedReductive_of_fieldSplitting.isAffineHom
  let a := commutativeDerivedCoverData T.Sbar.toGrp
    hT.isTorus_bar.isConnectedReductive_of_fieldSplitting
  have hd' := a.property.isDerivedSubgroup
  refine { Dbar := Grp.trivial (Over (Spec (CommRingCat.of F)))
           dbar := a.val, hd := hd, hdbar := hd', sc := isSimplyConnected_trivial
           iso := ?_, S := T.S, Sbar := T.Sbar, tor := hT.isTorus, tor_bar := hT.isTorus_bar
           f := 𝟙 _, b := 𝟙 _, hf := ?_, hb := ?_, q := T.q
           sq := (Category.comp_id _).trans (Category.id_comp _).symm }
  · let e := hd.commSourceIsoTrivial
    rw [hom_to_trivial_ext (hd.map hd' hT.reductiveObject.q) e.hom]
    infer_instance
  · rw [hd.2, derivedSubgroup_eq_bot_of_isCommMonObj]
    exact PerfectFieldSemisimpleRadical.isFppfQuotient_id _
  · rw [hd'.2, derivedSubgroup_eq_bot_of_isCommMonObj]
    exact PerfectFieldSemisimpleRadical.isFppfQuotient_id _

end Langlands.Endoscopy.Rigid.TorusObject.IsValid
