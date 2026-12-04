import Langlands.Correspondence.Laumon.CoverCompletionSwan
import Langlands.Correspondence.Laumon.CoverCompletionUpperRamificationProof
import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.Laumon.LadicSwanSemilinearTransport

/-!
# Swan conductors in the two completions at a point of a cover

The valued-field comparison of the two completions conjugates their absolute Galois groups
and identifies the two actions on the given representation. Transport of the ramification
groups then gives `CoverCompletionSwanStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel
open Langlands.Ramification.Local (localTopologicalData semilinearAutCongr)

universe u v

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The Swan conductor at a point of the cover agrees in the two completions. -/
theorem coverCompletionSwan : CoverCompletionSwanStatement.{u, v} := by
  intro k _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen _ τ hτ x cx s y _ c hv ℓ _ A
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : FiniteDimensional X.left.functionField Y.left.functionField :=
    f.left.finiteDimensional_functionField hgen
  have := finiteDimensional_pointCoverCompletionField cx τ hτ s
  let S := localTopologicalData (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)
  let := S.topology
  let := S.valuativeRel
  let := S.valuativeExtension
  let := S.localField
  have := S.moduleTopology
  have hcont : Continuous
      (algebraMap (LaurentSeries cx.datum.κ) (pointCoverCompletionField cx τ s)) :=
    (continuous_id.smul continuous_const).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm
  obtain ⟨e, he, Θ, hΘ, hι⟩ := exists_pointCoverCompletion_semilinear hτ hv hcont
  let conj := semilinearAutCongr e Θ hΘ
  let compare := conj.trans c.datum.φ.toMulEquiv
  let j : Gal(SeparableClosure Y.left.functionField/placeDecompositionField Y.left c.W c.Q) →*
      Gal(SeparableClosure Y.left.functionField/Y.left.functionField) :=
    AlgEquiv.restrictScalarsHom Y.left.functionField
  have hψ : pointCoverCompletionHom cx τ s = j.comp compare.toMonoidHom :=
    pointCoverCompletionHom_eq_comp_semilinearAutCongr e Θ hΘ hι
  have hcomp : c.datum.φ.symm.toMulEquiv.toMonoidHom.comp compare.toMonoidHom =
      conj.toMonoidHom := by
    exact MonoidHom.ext fun σ => c.datum.φ.symm_apply_apply (conj σ)
  refine (ladicSwan_eq_of_semilinear e he Θ hΘ (MonoidHom.id _)
    (A.restrict (pointCoverCompletionHom cx τ s))).trans ?_
  refine (congrArg (fun ψ ↦ ladicSwan conj.toMonoidHom (A.restrict ψ)) hψ).trans ?_
  refine (congrArg (fun m ↦ ladicSwan m
    ((A.restrict j).restrict compare.toMonoidHom)) hcomp.symm).trans ?_
  exact ladicSwan_comp_mulEquiv c.datum.φ.symm.toMulEquiv.toMonoidHom compare (A.restrict j)

end Langlands.Henniart.Laumon
