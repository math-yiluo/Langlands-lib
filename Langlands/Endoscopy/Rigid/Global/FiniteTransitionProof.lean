import Langlands.Endoscopy.Rigid.Global.FiniteTransitionStatement
import Langlands.Endoscopy.Rigid.Global.TateSigns
import Langlands.Endoscopy.Rigid.Global.RatioTransitionProof
import Langlands.Endoscopy.Rigid.Global.FiniteLocalInflationProof
import Langlands.ClassFieldTheory.Global.RealFundamentalClassProof

/-! # Distinguished finite rigid classes under change of index -/

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois ClassFieldTheory.Global Index.TateTower

universe u

set_option maxHeartbeats 1000000 in
theorem finiteTransition : FiniteTransitionStatement.{u} := by
  intro F _ _ ι i j h hi hj x hx
  obtain ⟨d, hd, rfl⟩ := hx
  obtain ⟨c, hc, _⟩ := Index.distinguishedClass_spec hi
    (i.infiniteCompatibility_of_real ι realFundamentalClassStatement)
  let : Algebra i.field j.field := (IntermediateField.inclusion (field_le h)).toAlgebra
  have : IsScalarTower F i.field j.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower i.field j.field (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hl : ∀ v : Place F, LocalComparison ι h v := by
    rintro (v | v)
    · exact infinite_comparison ι h v
    · exact finite_comparison ι h v tateFiniteInflation
  obtain ⟨t, ht⟩ := entries h c d hc hd (fun v => hl v.val)
  obtain ⟨a⟩ := hi.nonempty_places
  obtain ⟨b⟩ := hj.nonempty_places
  obtain ⟨s, hs⟩ := ratios_of_entries h c d hc hd a b t ht
  exact ⟨c, hc, (ratioTransition F ι i j h hi hj c.ratioComponent d.ratioComponent s hs).symm⟩

end Langlands.Endoscopy.Rigid.Global
